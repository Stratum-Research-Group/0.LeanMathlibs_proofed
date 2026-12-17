import Desingularization.LogResolution.ContractionFlows.RadicialFibrations
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.RelativeFiberData

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

def IsIntegralNoConstant (c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) : Prop := ∀ i, CoeffNormLeOne (c i) ∧ constantCoeff (c i) = 0

lemma IsIntegralNoConstant.isAdmissibleSubst {c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h : IsIntegralNoConstant c) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 c :=
  fun i => ⟨(h i).1, by rw [(h i).2, norm_zero]⟩

lemma IsIntegralNoConstant.hasSubst {c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h : IsIntegralNoConstant c) : HasSubst c :=
  hasSubst_of_constantCoeff_zero fun i => (h i).2

lemma IsIntegralNoConstant.hasBoundedCoeffs_subst {c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h : IsIntegralNoConstant c) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst c g) := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst fun i => (h i).2]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp h.isAdmissibleSubst le_rfl zero_le_one hg

lemma IsIntegralNoConstant.hasIntegralCoeffs_subst {c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h : IsIntegralNoConstant c) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (subst c g) := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst fun i => (h i).2]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_exponent_zero_iff.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_comp h.isAdmissibleSubst le_rfl zero_le_one zero_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_exponent_zero_of_norm_coeff_le hg))

lemma IsIntegralNoConstant.comp {c₁ c₂ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h1 : IsIntegralNoConstant c₁) (h2 : IsIntegralNoConstant c₂) :
    IsIntegralNoConstant fun i => subst c₂ (c₁ i) :=
  fun i => ⟨h2.hasIntegralCoeffs_subst (h1 i).1, constantCoeff_subst_eq_zero h2.hasSubst (fun l => (h2 l).2) (h1 i).2⟩

lemma IsIntegralNoConstant.subst_subst {c₁ c₂ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h1 : IsIntegralNoConstant c₁) (h2 : IsIntegralNoConstant c₂) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) :
    subst c₂ (subst c₁ g) = subst (fun i => subst c₂ (c₁ i)) g :=
  subst_comp_subst_apply h1.hasSubst h2.hasSubst g

lemma hasBoundedCoeffs_of_hasIntegralCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, h⟩

lemma hasIntegralCoeffs_mul {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f * g) := fun I => by
  have h1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_of_hasIntegralCoeffs hf) (hasBoundedCoeffs_of_hasIntegralCoeffs hg)) I
  have h2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (hasBoundedCoeffs_of_hasIntegralCoeffs hf) (hasBoundedCoeffs_of_hasIntegralCoeffs hg)
  have h3 : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf
  have h4 : Desingularization.NonarchimedeanAnalysis.supNorm g ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hg
  nlinarith [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg g]

lemma IsIntegralNoConstant.subst_sum_mul {c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h : IsIntegralNoConstant c) {ι : Type*} (s : Finset ι)
    (a b : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) : subst c (∑ i ∈ s, a i * b i) = ∑ i ∈ s, subst c (a i) * subst c (b i) := by
  rw [← coe_substAlgHom h.hasSubst, map_sum]
  simp only [map_mul]

lemma isRadicialSubst_X (p : ℕ) : IsRadicialSubst p (fun i => X i : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) := by
  have hX : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, subst (fun i => X i : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) g = g := fun g => by
    rw [subst_self]; rfl
  refine ⟨⟨fun i => ⟨fun I => ?_, constantCoeff_X i⟩, fun g _ I => ⟨I, by rw [hX]⟩⟩,
    ⟨0, fun f hf => ⟨f, hf, by rw [hX]; simp⟩⟩, 1, fun _ => 1, fun _ => fun I => ?_,
    fun f hf => ⟨fun _ => f, fun _ => hf, by simp [hX]⟩, fun a _ i => ?_⟩
  · rw [coeff_X]; split_ifs <;> simp
  · rw [coeff_one]; split_ifs <;> simp
  · simp only [hX, mul_one, Finset.univ_unique, Finset.sum_singleton]
    rw [Subsingleton.elim i default]

variable {p : ℕ}

theorem isRadicialSubst_comp {c₁ c₂ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h1 : IsRadicialSubst p c₁) (h2 : IsRadicialSubst p c₂) :
    IsRadicialSubst p (fun i => subst c₂ (c₁ i)) := by
  obtain ⟨⟨g1, cw1⟩, ⟨e1, he1⟩, d1, bas1, hb1i, hb1e, hb1n⟩ := h1
  obtain ⟨⟨g2, cw2⟩, ⟨e2, he2⟩, d2, bas2, hb2i, hb2e, hb2n⟩ := h2
  have G1 : IsIntegralNoConstant c₁ := g1
  have G2 : IsIntegralNoConstant c₂ := g2
  have hs := G1.subst_subst G2
  let e : Fin (d1 * d2) ≃ Fin d1 × Fin d2 := finProdFinEquiv.symm
  let bas : Fin (d1 * d2) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P := fun q => subst c₂ (bas1 (e q).1) * bas2 (e q).2
  have hre : ∀ F : Fin d1 → Fin d2 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, ∑ q, F (e q).1 (e q).2 = ∑ b, ∑ a, F a b := by
    intro F
    rw [e.sum_comp (fun x => F x.1 x.2), Fintype.sum_prod_type, Finset.sum_comm]
  have hkey : ∀ A : Fin (d1 * d2) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, ∑ q, subst (fun i => subst c₂ (c₁ i)) (A q) * bas q =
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
    fun q => hasIntegralCoeffs_mul (G2.hasIntegralCoeffs_subst (hb1i _)) (hb2i _), fun f hf => ?_, fun A hA q => ?_⟩
  · obtain ⟨I1, hI1⟩ := cw1 g hg I
    obtain ⟨I2, hI2⟩ := cw2 _ (G1.hasBoundedCoeffs_subst hg) I1
    exact ⟨I2, hI1.trans (by rw [← hs]; exact hI2)⟩
  · obtain ⟨g₂, hg₂i, hg₂⟩ := he2 f hf
    obtain ⟨g₁, hg₁i, hg₁⟩ := he1 g₂ hg₂i
    refine ⟨g₁, hg₁i, ?_⟩
    calc f ^ p ^ (e1 + e2) = (f ^ p ^ e2) ^ p ^ e1 := by rw [← pow_mul, ← pow_add, add_comm]
      _ = subst c₂ (g₂ ^ p ^ e1) := by rw [hg₂, subst_pow G2.hasSubst]
      _ = _ := by rw [hg₁, hs]
  · obtain ⟨a2, ha2b, ha2⟩ := hb2e f hf
    have h1' : ∀ b, ∃ a1 : Fin d1 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, (∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a1 a)) ∧
        a2 b = ∑ a, subst c₁ (a1 a) * bas1 a := fun b => hb1e _ (ha2b b)
    choose a1 ha1b ha1 using h1'
    refine ⟨fun q => a1 (e q).2 (e q).1, fun q => ha1b _ _, ?_⟩
    rw [hkey, ha2]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Equiv.apply_symm_apply]
    rw [← ha1 b]
  · set T : Fin d2 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P := fun b => ∑ a, subst c₁ (A (e.symm (a, b))) * bas1 a
    have hT : ∀ b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T b) := fun b => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun a _ =>
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (G1.hasBoundedCoeffs_subst (hA _)) (hasBoundedCoeffs_of_hasIntegralCoeffs (hb1i a))
    have s1 := hb1n (fun a => A (e.symm (a, (e q).2))) (fun a => hA _) (e q).1
    have s2 := hb2n T hT (e q).2
    simp only [Prod.mk.eta, Equiv.symm_apply_apply] at s1
    rw [hkey]
    exact s1.trans s2
end

section
variable {k : Type u} [Field k] {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]

def SpansBddSeries {M : Type u} [Field M] [Algebra k M] (c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (Ψ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) : Prop :=
  ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → ∃ (r : ℕ) (a : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (h : Fin r → M), (∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a s)) ∧
    g = ∑ s, subst c (a s) * Ψ (h s)

lemma spansBddSeries_X {M : Type u} [Field M] [Algebra k M] (Ψ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) :
    SpansBddSeries (fun i => X i : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) Ψ := fun g hg =>
  ⟨1, fun _ => g, fun _ => 1, fun _ => hg, by
    rw [subst_self]; simp⟩

theorem spansBddSeries_comp {M₁ M₂ : Type u} [Field M₁] [Field M₂] [Algebra k M₁] [Algebra k M₂]
    {c₁ c₂ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (G1 : IsIntegralNoConstant c₁) (G2 : IsIntegralNoConstant c₂) (ι₂ : M₁ →ₐ[k] M₂)
    {Ψ₁ : M₁ →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} {Ψ₂ : M₂ →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hΨ : ∀ h, Ψ₂ (ι₂ h) = subst c₂ (Ψ₁ h))
    (h1 : SpansBddSeries c₁ Ψ₁) (h2 : SpansBddSeries c₂ Ψ₂) : SpansBddSeries (fun i => subst c₂ (c₁ i)) Ψ₂ := by
  intro g hg
  obtain ⟨r, a, h, ha, hga⟩ := h2 g hg
  choose r' a' h' ha' hae using fun s => h1 (a s) (ha s)
  let E : (Σ s, Fin (r' s)) ≃ Fin (∑ s, r' s) := finSigmaFinEquiv
  let F : (s : Fin r) → Fin (r' s) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P := fun s t =>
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
end Desingularization.LogResolution.ArtinSchreierFlows.RelativeFiberData
