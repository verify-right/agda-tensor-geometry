// Run with scala-cli run FiniteBounds.scala
object FiniteBounds extends App {
  type Matrix = Vector[Vector[Int]]
  def det(a: Matrix): Int =
    if (a.isEmpty) 1
    else a.head.indices.map { j =>
      val sign = if (j % 2 == 0) 1 else -1
      sign * a.head(j) * det(a.tail.map(_.patch(j, Nil, 1)))
    }.sum

  // Triangle with a loop. The cycle balances and the loop column vanishes.
  val edges = Vector((0, 1), (1, 2), (2, 0), (1, 1))
  val minors = for {
    k <- 0 to 3
    vs <- (0 until 3).combinations(k)
    es <- edges.combinations(k)
  } yield det(vs.toVector.map(v => es.map { case (s, t) =>
    (if (t == v) 1 else 0) - (if (s == v) 1 else 0)
  }))
  require(minors.forall(x => x.abs <= 1))
  println(minors.groupBy(identity).view.mapValues(_.size).toMap)

  val blocks = List((2, 2, 3), (3, 3, 2)) // length, value, repetitions
  val (a, b) = (BigInt(3), BigInt(2))
  require(blocks.forall { case (l, x, _) => b.pow(l) * x <= a.pow(l) })
  val n = blocks.map { case (l, _, q) => l * q }.sum
  val value = blocks.map { case (_, x, q) => BigInt(x).pow(q) }.product
  require(b.pow(n) * value <= a.pow(n))
  println(s"${b.pow(n) * value} <= ${a.pow(n)}")

  // A nonzero minor of [2] gives no inverse modulo 2.
  require(det(Vector(Vector(2))) != 0 && !(0 to 1).exists(x => 2 * x % 2 == 1))
}
