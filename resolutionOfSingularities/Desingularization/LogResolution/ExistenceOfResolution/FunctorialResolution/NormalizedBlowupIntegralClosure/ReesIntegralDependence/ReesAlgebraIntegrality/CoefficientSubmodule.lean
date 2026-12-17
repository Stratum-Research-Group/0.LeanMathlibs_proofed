import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IntegralDependenceOverIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.TruncatedBigradedPresentation.BigradedFiltration
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.CoefficientSubmodule
universe u

section

open Polynomial

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.coefficientSubmodule (I J : Ideal A) (ν : ℕ × ℕ) : Submodule A K :=
  Submodule.map (Algebra.linearMap A K) (I ^ ν.1 * J ^ ν.2)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.mem_coefficientSubmodule {I J : Ideal A} {ν : ℕ × ℕ} {x : K} :
    x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.coefficientSubmodule I J ν ↔ ∃ a ∈ I ^ ν.1 * J ^ ν.2, algebraMap A K a = x := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.coefficientSubmodule]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.bigradedPow_pow (I J : Ideal A) (k : ℕ) (ν : ℕ × ℕ) :
    (I ^ ν.1 * J ^ ν.2) ^ k = I ^ (k • ν).1 * J ^ (k • ν).2 := by
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, ← pow_mul, mul_comm]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.bigradedPow_add (I J : Ideal A) (α β : ℕ × ℕ) :
    (I ^ α.1 * J ^ α.2) * (I ^ β.1 * J ^ β.2) = I ^ (α + β).1 * J ^ (α + β).2 := by
  simp only [Prod.fst_add, Prod.snd_add, pow_add]; ring

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.mul_mem_coefficientSubmodule {I J : Ideal A} {α β : ℕ × ℕ} {x y : K} (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.coefficientSubmodule I J α)
    (hy : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.coefficientSubmodule I J β) : x * y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.coefficientSubmodule I J (α + β) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.mem_coefficientSubmodule] at *
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a * b, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.bigradedPow_add I J α β ▸ Ideal.mul_mem_mul ha hb, map_mul _ _ _⟩

variable (K) in
def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.bigradedReesAlgebra (I J : Ideal A) : Subalgebra A (AddMonoidAlgebra K (ℕ × ℕ)) where
  carrier := {F | ∀ ν, F.coeff ν ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.coefficientSubmodule I J ν}
  mul_mem' {F H} hF hH ν := by
    classical
    rw [AddMonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    refine Submodule.sum_mem _ fun m₁ _ => Submodule.sum_mem _ fun m₂ _ => ?_
    dsimp only
    split_ifs with h
    · rw [← h]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.mul_mem_coefficientSubmodule (hF _) (hH _)
    · exact Submodule.zero_mem _
  add_mem' {F H} hF hH ν := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact Submodule.add_mem _ (hF ν) (hH ν)
  algebraMap_mem' c ν := by
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs with h
    · subst h; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.mem_coefficientSubmodule]; exact ⟨c, by simp, rfl⟩
    · exact Submodule.zero_mem _

open AddMonoidAlgebra in
lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegral_single_of_isIntegralOverIdealInAlgebra {I J : Ideal A} {ν : ℕ × ℕ} {x : K}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IsIntegralOverIdealInAlgebra (I ^ ν.1 * J ^ ν.2) x) : IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.bigradedReesAlgebra K I J) (single ν x) := by
  obtain ⟨n, a, ha, he⟩ := h
  have hb : ∀ i, single ((i + 1) • ν) (algebraMap A K (a (i + 1))) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.bigradedReesAlgebra K I J := by
    intro i μ
    rw [coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.mem_coefficientSubmodule]; exact ⟨a (i + 1), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.bigradedPow_pow I J (i + 1) ν ▸ ha (i + 1), rfl⟩
    · exact Submodule.zero_mem _
  refine ⟨X ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), C (⟨_, hb i⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.bigradedReesAlgebra K I J) * X ^ (n - i), ?_, ?_⟩
  · apply monic_X_pow_add
    refine (degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i _
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast (by omega : n - i < n + 1))
  · have hterm : ∀ i ∈ Finset.range (n + 1),
        eval₂ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.bigradedReesAlgebra K I J) (AddMonoidAlgebra K (ℕ × ℕ))) (single ν x)
          (C (⟨_, hb i⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.bigradedReesAlgebra K I J) * X ^ (n - i)) =
        single ((n + 1) • ν) (algebraMap A K (a (i + 1)) * x ^ (n - i)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [eval₂_mul, eval₂_C, eval₂_X_pow, single_pow]
      change single _ _ * single _ _ = _
      rw [single_mul_single, ← add_smul, show i + 1 + (n - i) = n + 1 by omega]
    rw [eval₂_add, eval₂_finsetSum, Finset.sum_congr rfl hterm, eval₂_X_pow, single_pow]
    have hs : ∀ (m : ℕ × ℕ) (g : ℕ → K) (s : Finset ℕ), ∑ i ∈ s, single m (g i) = single m (∑ i ∈ s, g i) :=
      fun m g s => (map_sum (singleAddHom m) g s).symm
    rw [hs, ← single_add, he, single_zero]

open AddMonoidAlgebra in
lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegralOverIdealInAlgebra_of_isIntegral_single {I J : Ideal A} {ν : ℕ × ℕ} {x : K}
    (h : IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.bigradedReesAlgebra K I J) (single ν x)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IsIntegralOverIdealInAlgebra (I ^ ν.1 * J ^ ν.2) x := by
  classical
  obtain ⟨p, hp, he⟩ := h
  obtain ⟨n, hn⟩ : ∃ n, p.natDegree = n := ⟨_, rfl⟩
  choose f hf1 hf2 using fun k μ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.mem_coefficientSubmodule.mp ((p.coeff k).2 μ)
  have E : x ^ n + ∑ k ∈ Finset.range n, algebraMap A K (f k ((n - k) • ν)) * x ^ k = 0 := by
    rw [hp.as_sum, hn] at he
    have := congrArg (fun F : AddMonoidAlgebra K (ℕ × ℕ) => F.coeff (n • ν)) he
    simp only [eval₂_add, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow, single_pow] at this
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at this
    rw [← this]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [hf2, coeff_mul_single_eq_coeff_mul ((n - k) • ν)]
    · rfl
    · intro m _
      have e : (n - k) • ν + k • ν = n • ν := by rw [← add_smul, Nat.sub_add_cancel hk.le]
      exact ⟨fun h => add_right_cancel (h.trans e.symm), fun h => h ▸ e⟩
  refine ⟨n, fun j => if j ≤ n then f (n - j) (j • ν) else 0, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.bigradedPow_pow]; exact hf1 _ _
    · exact Submodule.zero_mem _
  · have E' := congrArg (x * ·) E
    simp only [mul_add, Finset.mul_sum, mul_zero] at E'
    dsimp only
    rw [Finset.sum_range_succ, if_neg (by omega), map_zero, zero_mul, add_zero]
    rw [← Finset.sum_range_reflect] at E'
    rw [← E', pow_succ']
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [if_pos (by omega), show n - (i + 1) = n - 1 - i by omega, show n - (n - 1 - i) = i + 1 by omega,
      show n - i = n - 1 - i + 1 by omega, pow_succ']
    ring

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegralOverIdealInAlgebra_iff_isIntegral_single {I J : Ideal A} {ν : ℕ × ℕ} {x : K} :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IsIntegralOverIdealInAlgebra (I ^ ν.1 * J ^ ν.2) x ↔ IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.bigradedReesAlgebra K I J) (AddMonoidAlgebra.single ν x) :=
  ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegral_single_of_isIntegralOverIdealInAlgebra, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegralOverIdealInAlgebra_of_isIntegral_single⟩

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.pow_mul_mul_pow_eq (𝔠 IS : Ideal A) (ν : ℕ × ℕ) :
    𝔠 ^ ν.1 * (𝔠 * IS) ^ ν.2 = 𝔠 ^ (ν.1 + ν.2) * IS ^ ν.2 := by
  rw [mul_pow, pow_add]; ring

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegralOverIdealInAlgebra_mono {I I' : Ideal A} (h : I ≤ I') {x : K} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IsIntegralOverIdealInAlgebra I x) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IsIntegralOverIdealInAlgebra I' x := by
  obtain ⟨n, a, ha, he⟩ := hx
  exact ⟨n, a, fun i => Ideal.pow_right_mono h i (ha i), he⟩

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

open AddMonoidAlgebra in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.integralClosureFiltration (𝔠 IS : Ideal A) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.BigradedFiltration A K where
  piece ν :=
    { carrier := {x | IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.bigradedReesAlgebra K 𝔠 (𝔠 * IS)) (single ν x)}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, single_add] at *; exact hx.add hy
      zero_mem' := by simp only [Set.mem_ofPred_eq, single_zero]; exact isIntegral_zero
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq] at *
        rw [← smul_single, Algebra.smul_def, IsScalarTower.algebraMap_apply A (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.bigradedReesAlgebra K 𝔠 (𝔠 * IS))]
        exact isIntegral_algebraMap.mul hx }
  one_mem := by
    change IsIntegral _ (single 0 (1 : K))
    rw [← one_def]; exact isIntegral_one
  mul_mem ν ν' x y hx hy := by
    change IsIntegral _ (single (ν + ν') (x * y))
    rw [← single_mul_single]; exact IsIntegral.mul hx hy
  fl n n' x hx := by
    change IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.bigradedReesAlgebra K 𝔠 (𝔠 * IS)) (single (n, n' + 1) x) at hx
    change IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.bigradedReesAlgebra K 𝔠 (𝔠 * IS)) (single (n + 1, n') x)
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegralOverIdealInAlgebra_iff_isIntegral_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.pow_mul_mul_pow_eq] at *
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegralOverIdealInAlgebra_mono ?_ hx
    dsimp only
    rw [show n + (n' + 1) = n + 1 + n' by omega, pow_succ, ← mul_assoc]
    exact Ideal.mul_le_left (I := 𝔠 ^ (n + 1 + n') * IS ^ n') (J := IS)
  secondIdeal := IS

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.integralClosureFiltration_isIntegralClosureReesFiltration (𝔠 IS : Ideal A) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IsIntegralClosureReesFiltration (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.integralClosureFiltration (K := K) 𝔠 IS) 𝔠 IS := by
  refine ⟨rfl, fun ν => ?_⟩
  ext x
  change IsIntegral _ _ ↔ _
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegralOverIdealInAlgebra_iff_isIntegral_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.pow_mul_mul_pow_eq]
  rfl

end

section

attribute [local instance] Polynomial.algebra

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegral_of_isIntegral_of_forall_isIntegral {A G : Type*} [CommRing A] [CommRing G] [Algebra A G]
    {S R : Subalgebra A G} (h : ∀ s ∈ S, IsIntegral R s) {y : G} (hy : IsIntegral S y) :
    IsIntegral R y := by
  let ι : S →+* integralClosure R G :=
    { toFun := fun s => ⟨s, h s s.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hyC : IsIntegral (integralClosure R G) y := by
    obtain ⟨p, hp, he⟩ := hy
    refine ⟨p.map ι, hp.map ι, ?_⟩
    rw [eval₂_map]; exact he
  let C := integralClosure R G
  letI aRC : Algebra R C := C.algebra
  letI aCG : Algebra C G := C.toAlgebra
  let aRG : Algebra R G := R.toAlgebra
  letI : @IsScalarTower R C G aRC.toSMul aCG.toSMul aRG.toSMul :=
    @IsScalarTower.of_algebraMap_eq R C G R.toCommSemiring C.toCommSemiring inferInstance
      aRC aCG aRG (fun _ => rfl)
  letI : Algebra.IsIntegral R C := integralClosure.algebraIsIntegral
  exact isIntegral_trans (R := R) (A := C) y hyC

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

variable (K) in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.bigradedToIteratedPolynomial : AddMonoidAlgebra K (ℕ × ℕ) →ₐ[K] (AddMonoidAlgebra K (ℕ × ℕ))[X][X] :=
  AddMonoidAlgebra.lift K _ (ℕ × ℕ)
    { toFun := fun m : Multiplicative (ℕ × ℕ) => C (C (AddMonoidAlgebra.single (Multiplicative.toAdd m) 1) *
          X ^ (Multiplicative.toAdd m).1) * X ^ (Multiplicative.toAdd m).2
      map_one' := by simp [← AddMonoidAlgebra.one_def]
      map_mul' := fun a b => by
        have hs : AddMonoidAlgebra.single (Multiplicative.toAdd a + Multiplicative.toAdd b) (1 : K) =
            AddMonoidAlgebra.single (Multiplicative.toAdd a) 1 *
              AddMonoidAlgebra.single (Multiplicative.toAdd b) 1 := by
          rw [AddMonoidAlgebra.single_mul_single, mul_one]
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, pow_add, hs, map_mul]
        ring }

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.CoefficientSubmodule
