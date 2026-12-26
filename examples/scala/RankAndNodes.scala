// Run with scala RankAndNodes.scala. Independent arithmetic examples for
// docs/SharedRankBound.md and docs/RamifiedNodes.md, without Agda extraction.
object RankAndNodes:
  // For t = a/c compare 2^d (1+t)^n and 2^(qn) using integers.
  def certified(q: Int, d: Int, n: Int, a: BigInt, c: BigInt): Boolean =
    require(q >= 0 && d >= 0 && n > 0 && a >= 0 && c > 0)
    ((a + c).pow(n) << d) <= (c.pow(n) << (q * n))

  // Ascending coefficients in Z[X]/(X²-3). None represents infinity.
  case class Pair(x: BigInt, y: BigInt):
    def shift: Pair = Pair(3 * y, x)
    def -(z: Pair): Pair = Pair(x - z.x, y - z.y)
    def weight: Option[Int] =
      (ord(x).map(2 * _).toList ++ ord(y).map(v => 2 * v + 1)).minOption

  def ord(n: BigInt): Option[Int] =
    if n == 0 then None
    else if n % 3 == 0 then ord(n / 3).map(_ + 1)
    else Some(0)

  def node(n: Int): Pair =
    require(n >= 0)
    if n == 0 then Pair(0, 0)
    else
      val high = node(n / 3).shift
      Pair(high.x, high.y + n % 3)

  def main(args: Array[String]): Unit =
    assert(certified(2, 4, 3, 1, 2))
    assert(!certified(2, 5, 3, 1, 2))
    assert(node(7) - node(4) == Pair(3, 0))
    val nodes = Vector.tabulate(27)(node)
    for i <- nodes.indices; j <- nodes.indices do
      assert((nodes(i) - nodes(j)).weight == ord(i - j).map(_ + 1))
    println("Both certificate checks and 729 node comparisons passed.")
