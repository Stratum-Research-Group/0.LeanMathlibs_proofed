import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CotangentIndependenceCriteria
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

namespace ResidueCharacteristic

theorem intCast_notMem_of_le_of_natCast_mem {p : ℕ} [Fact p.Prime] {N : ℕ} {u z : Ideal (IntMvPolynomial N)} [hu : u.IsPrime] [hz : z.IsPrime]
    (huz : u ≤ z) (hpu : (p : IntMvPolynomial N) ∉ u) (hpz : (p : IntMvPolynomial N) ∈ z) :
    ∀ n : ℤ, n ≠ 0 → (algebraMap ℤ (IntMvPolynomial N) n) ∉ u := by
  intro n hn hnu
  set Q := Ideal.comap (algebraMap ℤ (IntMvPolynomial N)) u
  set P := Ideal.comap (algebraMap ℤ (IntMvPolynomial N)) z
  have hQ : Q.IsPrime := Ideal.comap_isPrime _ _
  have hP : P.IsPrime := Ideal.comap_isPrime _ _
  have hQne : Q ≠ ⊥ := by
    intro h
    have : n ∈ Q := hnu
    rw [h, Ideal.mem_bot] at this
    exact hn this
  have hQmax : Q.IsMaximal := hQ.isMaximal hQne
  have hle : Q ≤ P := Ideal.comap_mono huz
  have hEq : Q = P := hQmax.eq_of_le hP.ne_top hle
  have hpP : ((p : ℤ)) ∈ P := by
    show algebraMap ℤ (IntMvPolynomial N) (p : ℤ) ∈ z
    simpa using hpz
  rw [← hEq] at hpP
  apply hpu
  have : algebraMap ℤ (IntMvPolynomial N) (p : ℤ) ∈ u := hpP
  simpa using this

end ResidueCharacteristic

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
