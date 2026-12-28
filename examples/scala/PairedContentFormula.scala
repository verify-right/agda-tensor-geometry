// Run with scala PairedContentFormula.scala. Formulas (6.1) and (6.2) of Tomov's Theorem 6.1 on one small instance,
// as in Arithmetic.PairedContentFormula and Tensor.PairedRestriction, without Agda extraction.
object PairedContentFormula:
  type Matrix = Vector[Vector[BigInt]]
  // A polynomial as monomial exponents -> coefficient.
  type Poly = Map[Vector[Int], BigInt]

  def add(p: Poly, q: Poly): Poly = q.foldLeft(p) { case (r, (m, c)) => r.updated(m, r.getOrElse(m, BigInt(0)) + c) }
  def mul(p: Poly, q: Poly): Poly =
    p.foldLeft(Map.empty: Poly) { case (r, (m, c)) =>
      add(r, q.map { case (n, d) => m.zip(n).map(_ + _) -> c * d }) }

  def det(m: Vector[Vector[Poly]], k: Int): Poly =
    if m.isEmpty then Map(Vector.fill(k)(0) -> BigInt(1))
    else m.head.indices.foldLeft(Map.empty: Poly): (acc, c) =>
      val minor = m.tail.map(r => r.patch(c, Nil, 1))
      val term = mul(m.head(c), det(minor, k))
      add(acc, if c % 2 == 0 then term else term.map((mon, v) => mon -> -v))

  def intDet(m: Matrix): BigInt = det(m.map(_.map(x => Map(Vector.empty[Int] -> x))), 0).values.sum

  def select(n: Int, j: Int): Vector[Vector[Int]] = (0 until n).combinations(j).map(_.toVector).toVector
  def sub(c: Matrix, i: Vector[Int], k: Vector[Int]): Matrix = i.map(a => k.map(b => c(a)(b)))
  def gcd(xs: Iterable[BigInt]): BigInt = xs.foldLeft(BigInt(0))(_ gcd _)

  val a: Matrix = Vector(Vector(1, 1, 0, 2), Vector(0, 1, 1, 1), Vector(1, 0, 1, 3)).map(_.map(BigInt(_)))
  val b: Matrix = Vector(Vector(1, 0, 1, 1), Vector(1, 2, 0, 1), Vector(0, 1, 1, 0)).map(_.map(BigInt(_)))
  val w: Vector[BigInt] = Vector(2, 3, 5, 6).map(BigInt(_))
  val k: Int = w.size

  // D_j from the minors of A diag(w x) B^t.
  def contentBySymbolicMinors(j: Int): BigInt =
    val pencil = a.map(ra => b.map: rb =>
      (0 until k).foldLeft(Map.empty: Poly): (p, e) =>
        add(p, Map(Vector.tabulate(k)(x => if x == e then 1 else 0) -> ra(e) * w(e) * rb(e))))
    gcd(for i <- select(a.size, j); l <- select(b.size, j); c <- det(sub2(pencil, i, l), k).values yield c)

  def sub2(c: Vector[Vector[Poly]], i: Vector[Int], l: Vector[Int]) = i.map(x => l.map(y => c(x)(y)))

  // D_j from formula (6.1): one term for each set of j columns.
  def contentByColumnSets(j: Int): BigInt =
    gcd(select(k, j).map: cols =>
      cols.map(w).product *
        gcd(select(a.size, j).map(i => intDet(sub(a, i, cols)))) *
        gcd(select(b.size, j).map(i => intDet(sub(b, i, cols)))))

  // The restriction built from a selection that is good at p, checked entry by entry modulo p^h.
  def restricts(j: Int, p: Int, h: Int): Option[Boolean] =
    val q = BigInt(p).pow(h)
    val good = for
      cols <- select(k, j).iterator
      i <- select(a.size, j)
      l <- select(b.size, j)
      if (intDet(sub(a, i, cols)) * cols.map(w).product * intDet(sub(b, l, cols))) % p != 0
    yield (cols, i, l)
    good.nextOption().map: (cols, i, l) =>
      // Left inverse of the columns `cols`, supported on the rows `rows`.
      def left(c: Matrix, rows: Vector[Int]): Matrix =
        val m = sub(c, rows, cols)
        val inv = intDet(m).mod(q).modInverse(q)
        Vector.tabulate(j, c.size): (x, r) =>
          val y = rows.indexOf(r)
          if y < 0 then BigInt(0)
          else
            val minor = m.patch(y, Nil, 1).map(_.patch(x, Nil, 1))
            inv * (if (x + y) % 2 == 0 then 1 else -1) * intDet(minor)
      val (la, lb) = (left(a, i), left(b, l))
      val mid = Vector.tabulate(j, k)((x, e) => if cols(x) == e then w(e).modInverse(q) else BigInt(0))
      (for x <- 0 until j; y <- 0 until j; z <- 0 until j yield
        val entry = (for r <- a.indices; e <- 0 until k; s <- b.indices
          yield la(x)(r) * mid(y)(e) * lb(z)(s) * a(r)(e) * w(e) * b(s)(e)).sum
        (entry - (if x == y && y == z then 1 else 0)).mod(q) == 0
      ).forall(identity)

  @main def run(): Unit =
    for j <- 1 to 3 do
      val d = contentBySymbolicMinors(j)
      assert(d == contentByColumnSets(j), s"(6.1) fails for j = $j")
      for p <- List(2, 3, 5, 7); h <- 1 to 2 do
        val result = restricts(j, p, h)
        assert(result.isDefined == (d % p != 0), s"selection for j = $j, p = $p")
        assert(result.forall(identity), s"restriction for j = $j, p = $p, h = $h")
      println(s"D_$j = $d")
