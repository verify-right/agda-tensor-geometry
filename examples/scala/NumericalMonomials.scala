// Scala 2.13. Fourier–Motzkin elimination on logarithms of positive numbers.
// Each row means a * X^p <= b * X^q. The last row is a proposed consequence.
object NumericalMonomials extends App {
  type V = Vector[BigInt]
  def add(x: V, y: V): V = x.zip(y).map { case (i,j) => i+j }
  def pow(a: BigInt, n: BigInt): BigInt = {
    require(n >= 0)
    if (n == 0) BigInt(1)
    else {
      val h = pow(a, n / 2)
      h*h*(if (n.testBit(0)) a else BigInt(1))
    }
  }
  case class Rule(a: BigInt, p: V, b: BigInt, q: V) {
    require(a > 0 && b > 0 && p.size == q.size && (p ++ q).forall(_ >= 0))
  }
  // e dot t <= log(b/a), strict when the reversed target occurs.
  case class Row(e: V, a: BigInt, b: BigInt, uses: V) {
    def scale(n: BigInt): Row =
      Row(e.map(_*n), pow(a,n), pow(b,n), uses.map(_*n))
    def combine(r: Row): Row =
      Row(add(e,r.e), a*r.a, b*r.b, add(uses,r.uses))
    def conflict(first: Int): Boolean =
      e.forall(_ == 0) && (a > b || (a == b && uses.drop(first).exists(_ > 0)))
  }
  // Test whether every valid price satisfies at least one target.
  def disjunction(s: Vector[Rule], goals: Vector[Rule]): Option[V] = {
    require(goals.nonEmpty)
    val goal = goals.head
    val rules = s ++ goals.map(g => Rule(g.b,g.q,g.a,g.p))
    val rows = rules.zipWithIndex.map { case (r,i) =>
      require(r.p.size == goal.p.size)
      Row(add(r.p,r.q.map(-_)), r.a,r.b,
          Vector.tabulate[BigInt](rules.size)(j => if (i == j) 1 else 0))
    }
    val projected = goal.p.indices.foldLeft(rows) { (rs,i) =>
      val (pos, rest) = rs.partition(_.e(i) > 0)
      val (neg, keep) = rest.partition(_.e(i) < 0)
      keep ++ (for (p <- pos; n <- neg)
        yield p.scale(-n.e(i)).combine(n.scale(p.e(i))))
    }
    // A conflict without the goal diagnoses inconsistent premises first.
    val bad = projected.filter(_.conflict(s.size))
    bad.find(_.uses.drop(s.size).sum == 0).orElse(bad.headOption) match {
      case None => None
      case Some(r) =>
        val replay = rows.zip(r.uses).map { case (x,k) => x.scale(k) }.reduce(_.combine(_))
        require(replay == r && replay.conflict(s.size))
        Some(r.uses)
    }
  }
  def decide(s: Vector[Rule], goal: Rule): String =
    disjunction(s,Vector(goal)) match {
      case None => "countermodel exists"
      case Some(v) if v.last == 0 => "inconsistent premises"
      case Some(v) => "certificate " + v.mkString(",")
    }

  // Group words by exponent, adding the coefficients of coincident terms.
  type Poly = Map[V,BigInt]
  def expand(p: Poly, n: Int): Poly = {
    require(n > 0 && p.nonEmpty && p.values.forall(_ > 0))
    val unit: Poly = Map(Vector.fill[BigInt](p.head._1.size)(0) -> BigInt(1))
    (1 to n).foldLeft(unit) { (r,_) =>
      (for ((u,a) <- r.iterator; (v,b) <- p.iterator) yield (add(u,v),a*b))
        .toVector.groupMapReduce(_._1)(_._2)(_+_)
    }
  }
  // Returns either a separating term, or one row of multiplicities for
  // each left term. Column order is the supplied rules then right terms.
  case class Block(left: Poly, right: Vector[(V,BigInt)], loss: BigInt, weights: Map[V,V])
  def compare(s: Vector[Rule], p: Poly, q: Poly, n: Int): Either[V,Block] = {
    val d = p.head._1.size
    require((p.keys ++ q.keys).forall(v => v.size == d && v.forall(_ >= 0)))
    val l = expand(p,n)
    val r = expand(q,n)
    val targets = r.toVector
    val tests = l.map { case (u,a) =>
      u -> disjunction(s,targets.map { case (v,b) => Rule(a,u,r.size*b,v) })
    }
    tests.collectFirst { case (u,None) => u } match {
      case Some(u) => Left(u)
      case None =>
        val weights = tests.map { case (u,h) => u -> h.get }
        require(weights.values.forall(_.drop(s.size).sum > 0), "inconsistent premises")
        Right(Block(l,targets,BigInt(l.size)*r.size,weights))
    }
  }
  val z: V = Vector(0)
  val x: V = Vector(1)
  val results = Vector(
    decide(Vector.empty, Rule(2,z,3,z)),
    decide(Vector.empty, Rule(3,z,2,z)),
    decide(Vector(Rule(1,Vector(2),3,z)), Rule(1,x,2,z)),
    decide(Vector(Rule(1,Vector(2),3,z)), Rule(2,x,3,z)),
    decide(Vector(Rule(3,z,2,z)), Rule(1,x,1,x)),
    decide(Vector(Rule(1,Vector(1,1),1,Vector(1,0))), Rule(1,Vector(0,1),1,Vector(0,0))))
  require(results == Vector("certificate 1","countermodel exists","certificate 1,2",
    "countermodel exists","inconsistent premises","certificate 1,1"))
  results.foreach(println)
  for (n <- 0 to 32) {
    val c = (1 to n).foldLeft(BigInt(1))((a,i) => a*(n+i)/i)
    require(pow(4,n) <= (2*n+1)*c)
  }
  // 2X <= 1 + X^2, including odd blocks requiring a mixture.
  val lhs: Poly = Map(x -> BigInt(2))
  val rhs: Poly = Map(z -> BigInt(1),Vector[BigInt](2) -> BigInt(1))
  for (n <- 1 to 7) {
    val b = compare(Vector.empty,lhs,rhs,n).toOption.get
    require(b.loss == n+1)
    if (n == 1) require(b.weights(x).count(_ > 0) == 2)
  }
  require(compare(Vector.empty,rhs,lhs,3).isLeft)
  require(compare(Vector.empty,rhs,rhs,3).toOption.get.loss == 16)
  println("Nine polynomial block tests passed")
}
