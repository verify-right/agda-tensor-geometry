object Crossing {
  type Tensor = (Int, Int, Int, Int) => Int
  val bits = 0 until 2
  val wire: Tensor = (i, j, y, z) => if (i == j && y == z) 1 else 0
  def reverse(t: Tensor): Tensor = (i, j, y, z) => t(i, j, z, y)

  def factor(t: Tensor): Tensor = (i, j, y, z) =>
    (0 until 4).map { r =>
      val left = if (2 * i + y == r) 1 else 0
      left * t(r / 2, j, r % 2, z)
    }.sum

  def main(args: Array[String]): Unit = {
    val a: Tensor = (i, j, y, z) => if (i == 0) wire(i, j, y, z) else 0
    val b: Tensor = (i, j, y, z) => if (i == 1) wire(i, j, y, z) else 0
    val f = factor(a)
    val g = reverse(factor(reverse(b)))
    for (i <- bits; j <- bits; y <- bits; z <- bits)
      assert(f(i, j, y, z) + g(i, j, y, z) == wire(i, j, y, z))
    def contract(t: Tensor): Int = bits.map(i => (2 + i) * t(i, i, i, i)).sum
    val weights = List(contract(f), contract(g))
    assert(weights == List(2, 3))
    println(weights.mkString(" + ") + " = " + weights.sum)
  }
}
