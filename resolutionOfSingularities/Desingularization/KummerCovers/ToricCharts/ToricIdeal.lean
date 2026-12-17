import Desingularization.KummerCovers.ToricChart
import Desingularization.KummerCovers.MultiplicityBounds.ToricModelFlat

open AddMonoidAlgebra

universe u

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts

section

open Polynomial

theorem mem_span_of_isIntegral_div {C : Type u} [CommRing C] (w : C) (hw : w ∈ nonZeroDivisors C)
    (hred : IsReduced (C ⧸ Ideal.span {w})) (c : C)
    (hc : IsIntegral C (IsLocalization.mk' (Localization.Away w) c (⟨w, Submonoid.mem_powers w⟩ : Submonoid.powers w))) :
    c ∈ Ideal.span {w} := by
  obtain ⟨p, hp, hpz⟩ := hc
  have hinj : Function.Injective (algebraMap C (Localization.Away w)) :=
    IsLocalization.injective _ (Submonoid.powers_le.2 hw)
  have h1 := scaleRoots_aeval_eq_zero (r := w) hpz
  have e : IsLocalization.mk' (Localization.Away w) (w * c) (⟨w, Submonoid.mem_powers w⟩ : Submonoid.powers w) =
      algebraMap C _ c := by
    rw [IsLocalization.mk'_eq_iff_eq_mul, map_mul, mul_comm]
  rw [IsLocalization.mul_mk'_eq_mk'_of_mul, e, aeval_algebraMap_apply,
    ← map_zero (algebraMap C (Localization.Away w))] at h1
  have h2 : aeval c (scaleRoots p w) = 0 := hinj h1
  have h3 : (Ideal.Quotient.mk (Ideal.span {w}) c) ^ p.natDegree = 0 := by
    have h4 : (scaleRoots p w).map (Ideal.Quotient.mk (Ideal.span {w})) = X ^ p.natDegree := by
      ext i
      rw [Polynomial.coeff_map, coeff_scaleRoots, coeff_X_pow]
      rcases lt_trichotomy i p.natDegree with h | h | h
      · rw [if_neg h.ne, map_mul, map_pow, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self w),
          zero_pow (by omega), mul_zero]
      · subst h; rw [if_pos rfl, hp.coeff_natDegree, Nat.sub_self, pow_zero, mul_one, map_one]
      · rw [if_neg h.ne', coeff_eq_zero_of_natDegree_lt h, zero_mul, map_zero]
    have h5 : ((scaleRoots p w).map (Ideal.Quotient.mk (Ideal.span {w}))).eval
        (Ideal.Quotient.mk (Ideal.span {w}) c) = 0 := by
      rw [eval_map, eval₂_hom, ← coe_aeval_eq_eval, h2, map_zero]
    rwa [h4, eval_pow, eval_X] at h5
  exact Ideal.Quotient.eq_zero_iff_mem.1 (IsReduced.eq_zero _ ⟨_, h3⟩)

theorem exists_algebraMap_eq_of_isIntegral_div_pow {C : Type u} [CommRing C] (w : C) (hw : w ∈ nonZeroDivisors C)
    (hred : IsReduced (C ⧸ Ideal.span {w})) (k : ℕ) : ∀ c : C,
    IsIntegral C (IsLocalization.mk' (Localization.Away w) c
      (⟨w ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers w) k⟩ : Submonoid.powers w)) →
    ∃ c', algebraMap C _ c' = IsLocalization.mk' (Localization.Away w) c
      (⟨w ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers w) k⟩ : Submonoid.powers w) := by
  induction k with
  | zero =>
    intro c _
    refine ⟨c, ?_⟩
    rw [eq_comm, IsLocalization.mk'_eq_iff_eq_mul]
    simp
  | succ k ih =>
    intro c hz
    have hy : IsIntegral C
        (IsLocalization.mk' (Localization.Away w) c (⟨w, Submonoid.mem_powers w⟩ : Submonoid.powers w)) := by
      have : IsLocalization.mk' (Localization.Away w) c (⟨w, Submonoid.mem_powers w⟩ : Submonoid.powers w) =
          IsLocalization.mk' (Localization.Away w) c
            (⟨w ^ (k + 1), Submonoid.pow_mem _ (Submonoid.mem_powers w) (k + 1)⟩ : Submonoid.powers w) *
            algebraMap C _ (w ^ k) := by
        rw [IsLocalization.mk'_eq_iff_eq_mul, mul_assoc, ← map_mul, ← pow_succ]
        exact (IsLocalization.mk'_spec _ c _).symm
      rw [this]; exact hz.mul isIntegral_algebraMap
    obtain ⟨c', rfl⟩ := Ideal.mem_span_singleton'.1 (mem_span_of_isIntegral_div w hw hred c hy)
    have e : IsLocalization.mk' (Localization.Away w) (c' * w)
        (⟨w ^ (k + 1), Submonoid.pow_mem _ (Submonoid.mem_powers w) (k + 1)⟩ : Submonoid.powers w) =
        IsLocalization.mk' (Localization.Away w) c'
          (⟨w ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers w) k⟩ : Submonoid.powers w) := by
      rw [IsLocalization.mk'_eq_iff_eq]
      congr 1
      simp only [pow_succ]; ring
    rw [e] at hz ⊢
    exact ih c' hz

theorem exists_of_isIntegral_away {C : Type u} [CommRing C] (w : C) (hw : w ∈ nonZeroDivisors C)
    (hred : IsReduced (C ⧸ Ideal.span {w})) (z : Localization.Away w) (hz : IsIntegral C z) :
    ∃ c, algebraMap C _ c = z := by
  obtain ⟨⟨c, ⟨_, k, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers w) z
  exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.exists_algebraMap_eq_of_isIntegral_div_pow w hw hred k c hz

end

section

variable {O' : Type u} [CommRing O'] {n : ℕ} (Q : AddSubmonoid (Fin n → ℤ)) (κ : Type u) [CommRing κ]
  [Algebra O' κ]

noncomputable def faceHom (P : Q → Prop) [DecidablePred P] (h0 : P 0) (hadd : ∀ a b, P (a + b) ↔ P a ∧ P b) :
    AddMonoidAlgebra O' Q →ₐ[O'] AddMonoidAlgebra κ (Fin n → ℤ) :=
  AddMonoidAlgebra.lift O' (AddMonoidAlgebra κ (Fin n → ℤ)) Q
    { toFun := fun q => if P (Multiplicative.toAdd q) then single ((Multiplicative.toAdd q : Q) : Fin n → ℤ) 1 else 0
      map_one' := by simp [h0, AddMonoidAlgebra.one_def]
      map_mul' := fun a b => by
        simp only [toAdd_mul, hadd]
        by_cases ha : P (Multiplicative.toAdd a) <;> by_cases hb : P (Multiplicative.toAdd b) <;>
          simp [ha, hb, single_mul_single] }

theorem faceMap_coeff (P : Q → Prop) [DecidablePred P] (h0 : P 0) (hadd : ∀ a b, P (a + b) ↔ P a ∧ P b)
    (f : AddMonoidAlgebra O' Q) (q : Q) :
    (faceHom Q κ P h0 hadd f).coeff (q : Fin n → ℤ) = if P q then algebraMap O' κ (f.coeff q) else 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, coeff_add, Finsupp.add_apply, hx, hy, coeff_add, Finsupp.add_apply, map_add]
    split_ifs <;> simp
  | single a b =>
    rw [faceHom, lift_single]
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    by_cases ha : P a
    · rw [if_pos ha, smul_single, coeff_single, Finsupp.single_apply, coeff_single, Finsupp.single_apply]
      by_cases haq : a = q
      · subst haq; simp [ha, Algebra.smul_def]
      · have : (a : Fin n → ℤ) ≠ q := fun h => haq (Subtype.ext h)
        simp [haq, this]
    · rw [if_neg ha, smul_zero, coeff_zero, Finsupp.zero_apply, coeff_single, Finsupp.single_apply]
      by_cases haq : a = q
      · subst haq; simp [ha]
      · simp [haq]

end

section

set_option linter.unusedSectionVars false

variable {O' : Type u} [CommRing O'] [IsDomain O'] {n k : ℕ} (nr : Fin k → (Fin n → ℤ) →+ ℤ) {q₀ : Fin n → ℤ}
  (hq : ∀ i, nr i q₀ = 1) {ϖ : O'} (hϖ : Prime ϖ)

noncomputable abbrev toricIdeal (ϖ : O') : Ideal (AddMonoidAlgebra O' (monomialCone nr)) :=
  Ideal.span {AddMonoidAlgebra.single (⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ : monomialCone nr) (1 : O') -
    algebraMap O' (AddMonoidAlgebra O' (monomialCone nr)) ϖ}

include hϖ in
theorem isDomain_quotient_span_uniformizer : IsDomain (O' ⧸ Ideal.span {ϖ}) :=
  (Ideal.Quotient.isDomain_iff_prime _).2 ((Ideal.span_singleton_prime hϖ.ne_zero).2 hϖ)

theorem nonneg_of_mem_coneMonoid {a : Fin n → ℤ} (ha : a ∈ monomialCone nr) (i : Fin k) : 0 ≤ nr i a := ha i

theorem coordinate_add_eq_zero_iff (i : Fin k) (a b : monomialCone nr) :
    nr i ((a + b : monomialCone nr) : Fin n → ℤ) = 0 ↔ nr i (a : Fin n → ℤ) = 0 ∧ nr i (b : Fin n → ℤ) = 0 := by
  have ha := a.2 i; have hb := b.2 i
  simp only [AddSubmonoid.coe_add, map_add]
  omega

theorem algebraMap_addMonoidAlgebra_eq_single (r : O') (Q : AddSubmonoid (Fin n → ℤ)) :
    algebraMap O' (AddMonoidAlgebra O' Q) r = AddMonoidAlgebra.single 0 r := rfl

theorem smul_eq_zero_iff {Q : AddSubmonoid (Fin n → ℤ)} (hϖ0 : ϖ ≠ 0) (g : AddMonoidAlgebra O' Q) :
    ϖ • g = 0 ↔ g = 0 := by
  constructor
  · intro h
    ext q
    have := congrArg (fun x => x.coeff q) h
    simp only [coeff_smul, Finsupp.smul_apply, coeff_zero, Finsupp.zero_apply, smul_eq_mul] at this
    simpa [hϖ0] using this
  · rintro rfl; simp

include hϖ in

theorem isRadical_toricIdeal_sup :
    (toricIdeal nr hq ϖ ⊔ Ideal.span {algebraMap O' (AddMonoidAlgebra O' (monomialCone nr)) ϖ}).IsRadical := by
  classical
  have hκ := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.isDomain_quotient_span_uniformizer hϖ
  set J := toricIdeal nr hq ϖ ⊔ Ideal.span {algebraMap O' (AddMonoidAlgebra O' (monomialCone nr)) ϖ} with hJ
  have hϖJ : algebraMap O' (AddMonoidAlgebra O' (monomialCone nr)) ϖ ∈ J :=
    Ideal.mem_sup_right (Ideal.subset_span rfl)
  have hq0J : AddMonoidAlgebra.single (⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ : monomialCone nr) (1 : O') ∈ J := by
    have h1 : AddMonoidAlgebra.single (⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ : monomialCone nr) (1 : O') -
        algebraMap O' (AddMonoidAlgebra O' (monomialCone nr)) ϖ ∈ J := Ideal.mem_sup_left (Ideal.subset_span rfl)
    simpa using J.add_mem h1 hϖJ
  intro f ⟨N, hN⟩

  have hface : ∀ (i : Fin k) (q : monomialCone nr), nr i (q : Fin n → ℤ) = 0 → f.coeff q ∈ Ideal.span {ϖ} := by
    intro i q hqi
    let θ := faceHom (O' := O') (monomialCone nr) (O' ⧸ Ideal.span {ϖ}) (fun q => nr i (q : Fin n → ℤ) = 0) (by simp)
      (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.coordinate_add_eq_zero_iff nr i)
    have hθJ : ∀ g ∈ J, θ g = 0 := by
      intro g hg
      refine (sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_) : J ≤ RingHom.ker θ) hg
      · rintro _ rfl
        simp only [SetLike.mem_coe, RingHom.mem_ker]
        show θ _ = 0
        rw [map_sub, AlgHom.commutes]
        simp only [θ]
        rw [faceHom, lift_single]
        simp [hq i, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ϖ)]
      · rintro _ rfl
        show θ _ = 0
        rw [AlgHom.commutes]
        simp [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ϖ)]
    have h0 : θ f = 0 := by
      have : θ f ^ N = 0 := by rw [← map_pow]; exact hθJ _ hN
      exact IsReduced.eq_zero _ ⟨N, this⟩
    have := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.faceMap_coeff (O' := O') (monomialCone nr) (O' ⧸ Ideal.span {ϖ}) (fun q => nr i (q : Fin n → ℤ) = 0) (by simp)
      (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.coordinate_add_eq_zero_iff nr i) f q
    rw [h0, if_pos hqi, coeff_zero, Finsupp.zero_apply, eq_comm] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this
  rw [← sum_coeff_single f]
  refine Submodule.finsuppSum_mem _ _ _ _ fun q _ => ?_
  by_cases hall : ∀ i, nr i (q : Fin n → ℤ) ≠ 0
  · have hmem : (q : Fin n → ℤ) - q₀ ∈ monomialCone nr := fun i => by
      have := q.2 i; have := hall i; rw [map_sub, hq i]; omega
    have : AddMonoidAlgebra.single q (f.coeff q) = AddMonoidAlgebra.single (⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ : monomialCone nr) 1 *
        AddMonoidAlgebra.single (⟨_, hmem⟩ : monomialCone nr) (f.coeff q) := by
      rw [single_mul_single, one_mul]; congr 1; ext1; simp
    rw [this]; exact J.mul_mem_right _ hq0J
  · push_neg at hall
    obtain ⟨i, hi⟩ := hall
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (hface i q hi)
    have : AddMonoidAlgebra.single q (f.coeff q) =
        algebraMap O' (AddMonoidAlgebra O' (monomialCone nr)) ϖ * AddMonoidAlgebra.single q b := by
      rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.algebraMap_addMonoidAlgebra_eq_single, single_mul_single, zero_add, ← hb, mul_comm]
    rw [this]; exact J.mul_mem_right _ hϖJ

end

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts
