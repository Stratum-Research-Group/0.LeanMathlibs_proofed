import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricTensor
universe u
open scoped TensorProduct BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricTensorChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricBaseChange Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts

theorem exists_sub_of_isToric {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (hT : IsToric Q) (v : Fin r → ℤ) :
    ∃ a ∈ Q, ∃ b ∈ Q, v = a - b := by
  have hv : v ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := by rw [hT.2.2]; exact AddSubgroup.mem_top _
  induction hv using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, Q.zero_mem, by rw [sub_zero]⟩
  | zero => exact ⟨0, Q.zero_mem, 0, Q.zero_mem, by rw [sub_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨a', ha', b', hb', rfl⟩ := hy
    exact ⟨a + a', Q.add_mem ha ha', b + b', Q.add_mem hb hb', by abel⟩
  | neg x _ hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨b, hb, a, ha, by abel⟩

theorem exists_add_nsmul_mem_of_isInterior {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (hT : IsToric Q) {β : Fin r → ℤ} (hβ : IsInterior Q β)
    (v : Fin r → ℤ) : ∃ N : ℕ, v + N • β ∈ Q := by
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_sub_of_isToric hT v
  obtain ⟨n, hn⟩ := hβ.2 b hb
  exact ⟨n, by rw [show a - b + n • β = a + (n • β - b) by abel]; exact Q.add_mem ha hn⟩

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] {p : ℕ} {A : Subalgebra Λ K} {r : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ} (T : ToricAdicChart p A Q e α β) {Q' : AddSubmonoid (Fin r → ℤ)}
  (hQ : Q ≤ Q')

noncomputable def monomialHomToField : Multiplicative Q' →* K := (laurentMonomialHom e).comp (AddMonoidHom.toMultiplicative Q'.subtype)

theorem monomialHomToField_apply (q : Q') : monomialHomToField (e := e) (Q' := Q') (Multiplicative.ofAdd q) = unitMonomial e (q : Fin r → ℤ) := rfl

noncomputable def toField : ToricTensor T hQ →+* K :=
  lift T hQ (monoidAlgebraLift (monomialHomToField (e := e) (Q' := Q'))) A.val (fun q => by rw [monoidAlgebraLift_single, monomialHomToField_apply]; rfl)

theorem toField_includeMonoidAlgebra (m : AddMonoidAlgebra ULiftInt.{u} Q') : toField T hQ (includeMonoidAlgebra T hQ m) = monoidAlgebraLift (monomialHomToField (e := e) (Q' := Q')) m :=
  lift_includeMonoidAlgebra T hQ _ _ _ m

theorem toField_includeChart (a : A) : toField T hQ (includeChart T hQ a) = (a : K) := lift_includeChart T hQ _ _ _ a

theorem includeMonoidAlgebra_single_one_mul (a b : Q') : includeMonoidAlgebra T hQ (AddMonoidAlgebra.single a 1) * includeMonoidAlgebra T hQ (AddMonoidAlgebra.single b 1) =
    includeMonoidAlgebra T hQ (AddMonoidAlgebra.single (a + b) 1) := by
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]

theorem includeMonoidAlgebra_single_eq_mul_includeChart (q : Q') (c : ULiftInt.{u}) : includeMonoidAlgebra T hQ (AddMonoidAlgebra.single q c) =
    includeMonoidAlgebra T hQ (AddMonoidAlgebra.single q 1) * includeChart T hQ (monoidAlgebraLift (monomialHom T) (AddMonoidAlgebra.single 0 c)) := by
  letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (AddSubmonoid.inclusion hQ)
  have e1 : (AddMonoidAlgebra.single q c : AddMonoidAlgebra ULiftInt.{u} Q') = AddMonoidAlgebra.single q 1 *
      algebraMap (AddMonoidAlgebra ULiftInt.{u} Q) (AddMonoidAlgebra ULiftInt.{u} Q') (AddMonoidAlgebra.single 0 c) := by
    show _ = AddMonoidAlgebra.single q 1 * AddMonoidAlgebra.mapDomain (AddSubmonoid.inclusion hQ) (AddMonoidAlgebra.single 0 c)
    rw [AddMonoidAlgebra.mapDomain_single, map_zero, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  rw [e1, map_mul, algebraMap_eq_includeMonoidAlgebra]

noncomputable def boundaryMonomial : A := ⟨unitMonomial e β, T.emem β T.βint.1⟩

def HasBoundaryDenominator (x : ToricTensor T hQ) : Prop := ∃ N : ℕ, ∃ a : A, includeChart T hQ (boundaryMonomial T) ^ N * x = includeChart T hQ a

theorem hasBoundaryDenominator_add {x y : ToricTensor T hQ} (hx : HasBoundaryDenominator T hQ x) (hy : HasBoundaryDenominator T hQ y) : HasBoundaryDenominator T hQ (x + y) := by
  obtain ⟨N, a, ha⟩ := hx
  obtain ⟨M, b, hb⟩ := hy
  refine ⟨N + M, boundaryMonomial T ^ M * a + boundaryMonomial T ^ N * b, ?_⟩
  rw [map_add, map_mul, map_mul, map_pow, map_pow, ← ha, ← hb]; ring

theorem hasBoundaryDenominator_mul {x y : ToricTensor T hQ} (hx : HasBoundaryDenominator T hQ x) (hy : HasBoundaryDenominator T hQ y) : HasBoundaryDenominator T hQ (x * y) := by
  obtain ⟨N, a, ha⟩ := hx
  obtain ⟨M, b, hb⟩ := hy
  refine ⟨N + M, a * b, ?_⟩
  rw [map_mul, ← ha, ← hb]; ring

theorem hasBoundaryDenominator_includeChart (a : A) : HasBoundaryDenominator T hQ (includeChart T hQ a) := ⟨0, a, by rw [pow_zero, one_mul]⟩

theorem hasBoundaryDenominator_single (q : Q') : HasBoundaryDenominator T hQ (includeMonoidAlgebra T hQ (AddMonoidAlgebra.single q 1)) := by
  obtain ⟨N, hN⟩ := exists_add_nsmul_mem_of_isInterior T.toric T.βint (q : Fin r → ℤ)
  refine ⟨N, monomialHom T (Multiplicative.ofAdd ⟨_, hN⟩), ?_⟩
  have hb : includeChart T hQ (boundaryMonomial T) = includeMonoidAlgebra T hQ (AddMonoidAlgebra.single ⟨β, hQ T.βint.1⟩ 1) := by
    exact (includeMonoidAlgebra_single_inclusion T hQ ⟨β, T.βint.1⟩).symm
  rw [hb, ← includeMonoidAlgebra_single_inclusion]
  have hp : ∀ n : ℕ, includeMonoidAlgebra T hQ (AddMonoidAlgebra.single ⟨β, hQ T.βint.1⟩ 1) ^ n * includeMonoidAlgebra T hQ (AddMonoidAlgebra.single q 1) =
      includeMonoidAlgebra T hQ (AddMonoidAlgebra.single (⟨(q : Fin r → ℤ) + n • β, Q'.add_mem q.2 (Q'.nsmul_mem (hQ T.βint.1) n)⟩ : Q') 1) := by
    intro n
    induction n with
    | zero => rw [pow_zero, one_mul]; congr 2; exact Subtype.ext (by simp)
    | succ n ih =>
      rw [pow_succ, mul_right_comm, ih, includeMonoidAlgebra_single_one_mul]
      congr 2; apply Subtype.ext
      show (q : Fin r → ℤ) + n • β + β = (q : Fin r → ℤ) + (n + 1) • β
      rw [succ_nsmul, add_assoc]
  rw [hp N]; rfl

theorem hasBoundaryDenominator_includeMonoidAlgebra (m : AddMonoidAlgebra ULiftInt.{u} Q') : HasBoundaryDenominator T hQ (includeMonoidAlgebra T hQ m) := by
  induction m using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact ⟨0, 0, by rw [mul_zero, map_zero]⟩
  | add f g hf hg => rw [map_add]; exact hasBoundaryDenominator_add T hQ hf hg
  | single q c => rw [includeMonoidAlgebra_single_eq_mul_includeChart]; exact hasBoundaryDenominator_mul T hQ (hasBoundaryDenominator_single T hQ q) (hasBoundaryDenominator_includeChart T hQ _)

theorem hasBoundaryDenominator (x : ToricTensor T hQ) : HasBoundaryDenominator T hQ x := by
  induction x using toricTensor_induction_on T hQ with
  | h0 => exact ⟨0, 0, by rw [mul_zero, map_zero]⟩
  | hadd x y hx hy => exact hasBoundaryDenominator_add T hQ hx hy
  | hm m a => exact hasBoundaryDenominator_mul T hQ (hasBoundaryDenominator_includeMonoidAlgebra T hQ m) (hasBoundaryDenominator_includeChart T hQ a)

theorem exists_boundaryMonomial_pow_mul_eq_zero_of_toField_eq_zero (x : ToricTensor T hQ) (hx : toField T hQ x = 0) : ∃ N : ℕ, includeChart T hQ (boundaryMonomial T) ^ N * x = 0 := by
  obtain ⟨N, a, ha⟩ := hasBoundaryDenominator T hQ x
  refine ⟨N, ?_⟩
  have h1 := congrArg (toField T hQ) ha
  rw [map_mul, hx, mul_zero, toField_includeChart] at h1
  have : a = 0 := Subtype.ext h1.symm
  rw [ha, this, map_zero]

end
end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricTensorChart
