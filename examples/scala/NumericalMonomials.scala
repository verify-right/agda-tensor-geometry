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
    def conflict: Boolean =
      e.forall(_ == 0) && (a > b || (a == b && uses.last > 0))
  }
  def decide(s: Vector[Rule], goal: Rule): String = {
    val rules = s :+ Rule(goal.b,goal.q,goal.a,goal.p)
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
    val bad = projected.filter(_.conflict)
    bad.find(_.uses.last == 0).orElse(bad.headOption) match {
      case None => "countermodel exists"
      case Some(r) =>
        val replay = rows.zip(r.uses).map { case (x,k) => x.scale(k) }.reduce(_.combine(_))
        require(replay == r && replay.conflict)
        if (r.uses.last == 0) "inconsistent premises"
        else "certificate " + r.uses.mkString(",")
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
}
