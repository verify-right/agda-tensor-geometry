// Run with scala RelativeHomologyTorsion.scala. Torsion of simplicial homology counted by minors, as in
// Arithmetic.RelativeSimplicialHomology, without Agda extraction.
object RelativeHomologyTorsion:
  type Face = List[Int]
  type Matrix = Vector[Vector[BigInt]]

  def closure(facets: List[Face]): Set[Face] =
    facets.flatMap(f => (0 to f.size).flatMap(f.combinations(_))).toSet

  // Incidence matrix from the faces of K outside L with s + 1 vertices to those with s vertices.
  def boundary(k: Set[Face], l: Set[Face], s: Int): Matrix =
    def cells(n: Int) = (k -- l).filter(_.size == n).toVector.sortBy(_.mkString)
    cells(s).map(low => cells(s + 1).map: high =>
      if low.forall(high.contains) then BigInt(if high.indexWhere(v => !low.contains(v)) % 2 == 0 then 1 else -1)
      else BigInt(0))

  // Fraction-free Gaussian elimination (Bareiss).
  def det(m: Matrix): BigInt =
    def go(m: Matrix, previous: BigInt, sign: Int): BigInt =
      if m.isEmpty then previous * sign
      else m.indexWhere(_.head != 0) match
        case -1 => 0
        case p =>
          val row = m(p)
          val rest = m.patch(p, Nil, 1)
          go(rest.map(r => r.indices.tail.toVector.map(j => (r(j) * row.head - r.head * row(j)) / previous)),
            row.head, if p % 2 == 0 then sign else -sign)
    go(m, 1, 1)

  def minorsGcd(m: Matrix, size: Int): BigInt =
    val rows = m.indices.combinations(size)
    rows.foldLeft(BigInt(0)): (g, is) =>
      m.head.indices.combinations(size).foldLeft(g): (h, js) =>
        h.gcd(det(is.toVector.map(i => js.toVector.map(j => m(i)(j)))))

  def rank(m: Matrix): Int =
    (math.min(m.size, m.headOption.fold(0)(_.size)) to 0 by -1).find(r => minorsGcd(m, r) != 0).get

  // |Tor H_i(K, L)|: the minors of the matrix from dimension i + 1 to dimension i.
  def torsion(k: Set[Face], l: Set[Face], i: Int): BigInt =
    val m = boundary(k, l, i + 1)
    if m.isEmpty || m.head.isEmpty then 1 else minorsGcd(m, rank(m))

  // The six-vertex triangulation of the real projective plane.
  val projectivePlane: Set[Face] = closure(
    List("012", "013", "024", "035", "045", "125", "134", "145", "234", "235").map(_.toList.map(_.asDigit)))

  @main def run(): Unit =
    val empty: Set[Face] = Set(Nil)
    assert(torsion(projectivePlane, empty, 0) == 1)
    assert(torsion(projectivePlane, empty, 1) == 2) // H_1 = Z/2
    assert(torsion(projectivePlane, empty, 2) == 1)
    // Relative to a vertex, H_1 is unchanged.
    assert(torsion(projectivePlane, closure(List(List(0))), 1) == 2)
    println("torsion of H_1 of the projective plane: 2")
