import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ValuationFiberCriteria
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.RootAdjunction

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

def IsAdmissible (c : Fin m → series m P) : Prop := ∀ i, IntegralityCondition (c i) ∧ constantCoeff (c i) = 0

lemma IsAdmissible.isAdmissible {c : Fin m → series m P} (h : IsAdmissible c) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible 0 c :=
  fun i => ⟨(h i).1, by rw [(h i).2, norm_zero]⟩

lemma IsAdmissible.hasSubst {c : Fin m → series m P} (h : IsAdmissible c) : HasSubst c :=
  hasSubst_of_constantCoeff_zero fun i => (h i).2

lemma IsAdmissible.hasBoundedCoeffs {c : Fin m → series m P} (h : IsAdmissible c) {g : series m P} (hg : IsBounded g) : IsBounded (subst c g) := by
  rw [← comp_eq_subst fun i => (h i).2]
  exact hasBoundedCoeffs_comp h.isAdmissible le_rfl zero_le_one hg

lemma IsAdmissible.isIntegral {c : Fin m → series m P} (h : IsAdmissible c) {g : series m P} (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (subst c g) := by
  rw [← comp_eq_subst fun i => (h i).2]
  exact mem_filtration_zero_iff.1 (mem_filtration_comp h.isAdmissible le_rfl zero_le_one zero_le_one (mem_filtration_of_hasBoundedCoeffs hg))

lemma IsAdmissible.comp {c₁ c₂ : Fin m → series m P} (h1 : IsAdmissible c₁) (h2 : IsAdmissible c₂) :
    IsAdmissible fun i => subst c₂ (c₁ i) :=
  fun i => ⟨h2.isIntegral (h1 i).1, constantCoeff_subst_eq_zero h2.hasSubst (fun l => (h2 l).2) (h1 i).2⟩

lemma IsAdmissible.subst_subst {c₁ c₂ : Fin m → series m P} (h1 : IsAdmissible c₁) (h2 : IsAdmissible c₂) (g : series m P) :
    subst c₂ (subst c₁ g) = subst (fun i => subst c₂ (c₁ i)) g :=
  subst_comp_subst_apply h1.hasSubst h2.hasSubst g

lemma bounded_of_isIntegral {f : series m P} (h : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : IsBounded f := ⟨1, h⟩

lemma isIntegral_mul {f g : series m P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f * g) := fun I => by
  have h1 := norm_coeff_le_supNorm (hasBoundedCoeffs_mul (bounded_of_isIntegral hf) (bounded_of_isIntegral hg)) I
  have h2 := supNorm_mul_le (bounded_of_isIntegral hf) (bounded_of_isIntegral hg)
  have h3 : supNorm f ≤ 1 := supNorm_le zero_le_one hf
  have h4 : supNorm g ≤ 1 := supNorm_le zero_le_one hg
  nlinarith [supNorm_nonneg f, supNorm_nonneg g]

lemma IsAdmissible.subst_sum_mul {c : Fin m → series m P} (h : IsAdmissible c) {ι : Type*} (s : Finset ι)
    (a b : ι → series m P) : subst c (∑ i ∈ s, a i * b i) = ∑ i ∈ s, subst c (a i) * subst c (b i) := by
  rw [← coe_substAlgHom h.hasSubst, map_sum]
  simp only [map_mul]

lemma isRadical_X (p : ℕ) : IsRadical p (fun i => X i : Fin m → series m P) := by
  have hX : ∀ g : series m P, subst (fun i => X i : Fin m → series m P) g = g := fun g => by
    rw [subst_self]; rfl
  refine ⟨⟨fun i => ⟨fun I => ?_, constantCoeff_X i⟩, fun g _ I => ⟨I, by rw [hX]⟩⟩,
    ⟨0, fun f hf => ⟨f, hf, by rw [hX]; simp⟩⟩, 1, fun _ => 1, fun _ => fun I => ?_,
    fun f hf => ⟨fun _ => f, fun _ => hf, by simp [hX]⟩, fun a _ i => ?_⟩
  · rw [coeff_X]; split_ifs <;> simp
  · rw [coeff_one]; split_ifs <;> simp
  · simp only [hX, mul_one, Finset.univ_unique, Finset.sum_singleton]
    rw [Subsingleton.elim i default]

variable {p : ℕ}

theorem isRadical_comp {c₁ c₂ : Fin m → series m P} (h1 : IsRadical p c₁) (h2 : IsRadical p c₂) :
    IsRadical p (fun i => subst c₂ (c₁ i)) := by
  obtain ⟨⟨g1, cw1⟩, ⟨e1, he1⟩, d1, bas1, hb1i, hb1e, hb1n⟩ := h1
  obtain ⟨⟨g2, cw2⟩, ⟨e2, he2⟩, d2, bas2, hb2i, hb2e, hb2n⟩ := h2
  have G1 : IsAdmissible c₁ := g1
  have G2 : IsAdmissible c₂ := g2
  have hs := G1.subst_subst G2
  let e : Fin (d1 * d2) ≃ Fin d1 × Fin d2 := finProdFinEquiv.symm
  let bas : Fin (d1 * d2) → series m P := fun q => subst c₂ (bas1 (e q).1) * bas2 (e q).2
  have hre : ∀ F : Fin d1 → Fin d2 → series m P, ∑ q, F (e q).1 (e q).2 = ∑ b, ∑ a, F a b := by
    intro F
    rw [e.sum_comp (fun x => F x.1 x.2), Fintype.sum_prod_type, Finset.sum_comm]
  have hkey : ∀ A : Fin (d1 * d2) → series m P, ∑ q, subst (fun i => subst c₂ (c₁ i)) (A q) * bas q =
      ∑ b, subst c₂ (∑ a, subst c₁ (A (e.symm (a, b))) * bas1 a) * bas2 b := by
    intro A
    have := hre fun a b => subst (fun i => subst c₂ (c₁ i)) (A (e.symm (a, b))) *
      (subst c₂ (bas1 a) * bas2 b)
    simp only [Prod.mk.eta, Equiv.symm_apply_apply] at this
    rw [show ∑ q, subst (fun i => subst c₂ (c₁ i)) (A q) * bas q =
      ∑ q, subst (fun i => subst c₂ (c₁ i)) (A q) *
        (subst c₂ (bas1 (e q).1) * bas2 (e q).2) from rfl, this]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [G2.subst_sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hs, mul_assoc]
  refine ⟨⟨G1.comp G2, fun g hg I => ?_⟩, ⟨e1 + e2, fun f hf => ?_⟩, d1 * d2, bas,
    fun q => isIntegral_mul (G2.isIntegral (hb1i _)) (hb2i _), fun f hf => ?_, fun A hA q => ?_⟩
  · obtain ⟨I1, hI1⟩ := cw1 g hg I
    obtain ⟨I2, hI2⟩ := cw2 _ (G1.hasBoundedCoeffs hg) I1
    exact ⟨I2, hI1.trans (by rw [← hs]; exact hI2)⟩
  · obtain ⟨g₂, hg₂i, hg₂⟩ := he2 f hf
    obtain ⟨g₁, hg₁i, hg₁⟩ := he1 g₂ hg₂i
    refine ⟨g₁, hg₁i, ?_⟩
    calc f ^ p ^ (e1 + e2) = (f ^ p ^ e2) ^ p ^ e1 := by rw [← pow_mul, ← pow_add, add_comm]
      _ = subst c₂ (g₂ ^ p ^ e1) := by rw [hg₂, subst_pow G2.hasSubst]
      _ = _ := by rw [hg₁, hs]
  · obtain ⟨a2, ha2b, ha2⟩ := hb2e f hf
    have h1' : ∀ b, ∃ a1 : Fin d1 → series m P, (∀ a, IsBounded (a1 a)) ∧
        a2 b = ∑ a, subst c₁ (a1 a) * bas1 a := fun b => hb1e _ (ha2b b)
    choose a1 ha1b ha1 using h1'
    refine ⟨fun q => a1 (e q).2 (e q).1, fun q => ha1b _ _, ?_⟩
    rw [hkey, ha2]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Equiv.apply_symm_apply]
    rw [← ha1 b]
  · set T : Fin d2 → series m P := fun b => ∑ a, subst c₁ (A (e.symm (a, b))) * bas1 a
    have hT : ∀ b, IsBounded (T b) := fun b => hasBoundedCoeffs_sum _ _ fun a _ =>
      hasBoundedCoeffs_mul (G1.hasBoundedCoeffs (hA _)) (bounded_of_isIntegral (hb1i a))
    have s1 := hb1n (fun a => A (e.symm (a, (e q).2))) (fun a => hA _) (e q).1
    have s2 := hb2n T hT (e q).2
    simp only [Prod.mk.eta, Equiv.symm_apply_apply] at s1
    rw [hkey]
    exact s1.trans s2
end

section
variable {k : Type u} [Field k] {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]

def spanClosure {M : Type u} [Field M] [Algebra k M] (c : Fin m → series m P) (Ψ : M →ₐ[k] series m P) : Prop :=
  ∀ g : series m P, IsBounded g → ∃ (r : ℕ) (a : Fin r → series m P) (h : Fin r → M), (∀ s, IsBounded (a s)) ∧
    g = ∑ s, subst c (a s) * Ψ (h s)

lemma spanClosed_X {M : Type u} [Field M] [Algebra k M] (Ψ : M →ₐ[k] series m P) :
    spanClosure (fun i => X i : Fin m → series m P) Ψ := fun g hg =>
  ⟨1, fun _ => g, fun _ => 1, fun _ => hg, by
    rw [subst_self]; simp⟩

theorem spanClosed_comp {M₁ M₂ : Type u} [Field M₁] [Field M₂] [Algebra k M₁] [Algebra k M₂]
    {c₁ c₂ : Fin m → series m P} (G1 : IsAdmissible c₁) (G2 : IsAdmissible c₂) (ι₂ : M₁ →ₐ[k] M₂)
    {Ψ₁ : M₁ →ₐ[k] series m P} {Ψ₂ : M₂ →ₐ[k] series m P} (hΨ : ∀ h, Ψ₂ (ι₂ h) = subst c₂ (Ψ₁ h))
    (h1 : spanClosure c₁ Ψ₁) (h2 : spanClosure c₂ Ψ₂) : spanClosure (fun i => subst c₂ (c₁ i)) Ψ₂ := by
  intro g hg
  obtain ⟨r, a, h, ha, hga⟩ := h2 g hg
  choose r' a' h' ha' hae using fun s => h1 (a s) (ha s)
  let E : (Σ s, Fin (r' s)) ≃ Fin (∑ s, r' s) := finSigmaFinEquiv
  let F : (s : Fin r) → Fin (r' s) → series m P := fun s t =>
    subst (fun i => subst c₂ (c₁ i)) (a' s t) * Ψ₂ (ι₂ (h' s t) * h s)
  refine ⟨∑ s, r' s, fun q => a' (E.symm q).1 (E.symm q).2,
    fun q => ι₂ (h' (E.symm q).1 (E.symm q).2) * h (E.symm q).1, fun q => ha' _ _, ?_⟩
  have key : ∀ s, subst c₂ (a s) * Ψ₂ (h s) = ∑ t, F s t := by
    intro s
    rw [hae s, G2.subst_sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [F]
    rw [G1.subst_subst G2, map_mul, hΨ, mul_assoc]
  calc g = ∑ s, subst c₂ (a s) * Ψ₂ (h s) := hga
    _ = ∑ s, ∑ t, F s t := Finset.sum_congr rfl fun s _ => key s
    _ = ∑ x : (Σ s, Fin (r' s)), F x.1 x.2 := by rw [Fintype.sum_sigma]
    _ = ∑ q, F (E.symm q).1 (E.symm q).2 := (Equiv.sum_comp E.symm (fun x => F x.1 x.2)).symm
end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.RootAdjunction
