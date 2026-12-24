// Executable check (not a proof): W2(F_p) -> Z/p^2, (x0,x1) |-> x0^p + p*x1, for p = 2, 3.
// Run: scala-cli run WittLength2Fp.scala   (or scala WittLength2Fp.scala)
object WittLength2Fp:
  def carry(p: Int, a: Int, b: Int): Int = p match
    case 2 => -a * b
    case 3 => -(a * a * b + a * b * b)
  def run(p: Int): Boolean =
    val q = p * p
    def m(n: Int) = ((n % q) + q) % q
    def mp(n: Int) = ((n % p) + p) % p
    def phi(x: (Int, Int)) = m(math.pow(x._1, p).toInt + p * x._2)
    val xs = for a <- 0 until p; b <- 0 until p yield (a, b)
    def addExact(x: (Int, Int), y: (Int, Int)) =
      (mp(x._1 + y._1), mp(x._2 + y._2 + carry(p, x._1, y._1)))
    def mul(x: (Int, Int), y: (Int, Int)) =
      (mp(x._1 * y._1), mp(math.pow(x._1, p).toInt * y._2 + math.pow(y._1, p).toInt * x._2 + p * x._2 * y._2))
    val homAdd = (for x <- xs; y <- xs yield phi(addExact(x, y)) == m(phi(x) + phi(y))).forall(identity)
    val homMul = (for x <- xs; y <- xs yield phi(mul(x, y)) == m(phi(x) * phi(y))).forall(identity)
    val bij = xs.map(phi).toSet == (0 until q).toSet
    homAdd && homMul && bij
  @main def main(): Unit =
    for p <- Seq(2, 3) do println(s"p=$p: ghost map is a ring isomorphism onto Z/p^2: ${run(p)}")
