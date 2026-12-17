import Desingularization.SemistableReduction.AdditivePolynomials.LowerTriangularSubstitution

open scoped NNReal Topology
open MvPolynomial Filter

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.PivotBasis
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

lemma le_of_pow_le_of_one_le {a B : ℝ} (hB : 1 ≤ B) {k : ℕ} (hk : k ≠ 0) (h : a ^ k ≤ B) :
    a ≤ B := by
  rcases le_or_gt a 1 with h1 | h1
  · exact h1.trans hB
  · exact (le_self_pow₀ h1.le hk).trans h

section
variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {K : Type u} [NormedField K] [IsUltrametricDist K]
  {Rg : Subring (∀ n, H n)} {π : Rg →+* K}

def evalRingHom (Rg : Subring (∀ n, H n)) (n : ℕ) : Rg →+* H n := (Pi.evalRingHom H n).comp Rg.subtype

lemma evalRingHom_apply (n : ℕ) (x : Rg) : evalRingHom Rg n x = (x : ∀ n, H n) n := rfl

lemma ext_of_evalRingHom_eq {x y : Rg} (h : ∀ n, evalRingHom Rg n x = evalRingHom Rg n y) : x = y :=
  Subtype.ext (funext h)

lemma norm_map_eq_of_eventually_rpow_eq (hlim : ∀ x : Rg, Tendsto (fun n => ‖(x : ∀ n, H n) n‖ ^ (1 / t n)) U
      (𝓝 ‖π x‖)) (x : Rg) (c : ℝ) (h : ∀ᶠ n in U, ‖(x : ∀ n, H n) n‖ ^ (1 / t n) = c) :
    ‖π x‖ = c :=
  tendsto_nhds_unique (hlim x) (tendsto_const_nhds.congr' (h.mono fun _ hn => hn.symm))

lemma norm_map_le_of_forall_rpow_le (hlim : ∀ x : Rg, Tendsto (fun n => ‖(x : ∀ n, H n) n‖ ^ (1 / t n)) U
      (𝓝 ‖π x‖)) (x : Rg) (c : ℝ) (h : ∀ n, ‖(x : ∀ n, H n) n‖ ^ (1 / t n) ≤ c) :
    ‖π x‖ ≤ c :=
  le_of_tendsto (hlim x) (Eventually.of_forall h)

lemma tendsto_one_div_atTop (htpos : ∀ n, 0 < t n) (ht0 : Tendsto t U (𝓝 0)) :
    Tendsto (fun n => 1 / t n) U atTop := by
  have : Tendsto t U (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨ht0, Eventually.of_forall fun n => htpos n⟩
  simp only [one_div]
  exact tendsto_inv_nhdsGT_zero.comp this

lemma map_eq_zero_of_forall_norm_le_of_lt_one (hlim : ∀ x : Rg, Tendsto (fun n => ‖(x : ∀ n, H n) n‖ ^ (1 / t n)) U
      (𝓝 ‖π x‖)) (htpos : ∀ n, 0 < t n) (ht0 : Tendsto t U (𝓝 0)) (x : Rg) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (h : ∀ n, ‖(x : ∀ n, H n) n‖ ≤ c) : π x = 0 := by
  have hc : Tendsto (fun n => c ^ (1 / t n)) U (𝓝 0) :=
    (tendsto_rpow_atTop_of_base_lt_one c (by linarith) hc1).comp (tendsto_one_div_atTop htpos ht0)
  have hsq : Tendsto (fun n => ‖(x : ∀ n, H n) n‖ ^ (1 / t n)) U (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
      (fun n => Real.rpow_nonneg (norm_nonneg _) _)
      (fun n => Real.rpow_le_rpow (norm_nonneg _) (h n) (by have := htpos n; positivity))
  have := tendsto_nhds_unique (hlim x) hsq
  exact norm_eq_zero.1 this

end

section
variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {K : Type u} [NormedField K] [IsUltrametricDist K]
  {Rg : Subring (∀ n, H n)} {π : Rg →+* K}

structure IsGrowthUltralimit (H : ℕ → Type u) [∀ n, NormedField (H n)] (t : ℕ → ℝ) (U : Ultrafilter ℕ)
    (K : Type u) [NormedField K] (Rg : Subring (∀ n, H n)) (π : Rg →+* K) : Prop where
  mem : ∀ x : ∀ n, H n, x ∈ Rg ↔ ∃ C : ℝ, ∀ n, ‖x n‖ ≤ Real.exp (C * t n)
  lim : ∀ x : Rg, Tendsto (fun n => ‖(x : ∀ n, H n) n‖ ^ (1 / t n)) U (𝓝 ‖π x‖)
  tpos : ∀ n, 0 < t n
  t0 : Tendsto t U (𝓝 0)
  surj : Function.Surjective π

def ofExpBound (hc : IsGrowthUltralimit H t U K Rg π) (f : ∀ n, H n) (C : ℝ) (h : ∀ n, ‖f n‖ ≤ Real.exp (C * t n)) :
    Rg := ⟨f, (hc.mem f).2 ⟨C, h⟩⟩

lemma evalRingHom_ofExpBound (hc : IsGrowthUltralimit H t U K Rg π) (f : ∀ n, H n) (C : ℝ)
    (h : ∀ n, ‖f n‖ ≤ Real.exp (C * t n)) (n : ℕ) : evalRingHom Rg n (ofExpBound hc f C h) = f n := rfl

variable {E : Type u} [NormedField E] [IsUltrametricDist E]

noncomputable def valuationRingToSubring (hc : IsGrowthUltralimit H t U K Rg π) (T : ∀ n, E →+* H n) (hT : ∀ n x, ‖T n x‖ = ‖x‖) :
    normValuationSubring E →+* Rg :=
  (RingHom.pi fun n => (T n).comp (normValuationSubring E).subtype).codRestrict Rg fun a =>
    (hc.mem _).2 ⟨0, fun n => by
      show ‖T n (a : E)‖ ≤ _
      rw [hT, zero_mul, Real.exp_zero]; exact mem_normValuationSubring_iff.1 a.2⟩

lemma evalRingHom_valuationRingToSubring (hc : IsGrowthUltralimit H t U K Rg π) (T : ∀ n, E →+* H n) (hT : ∀ n x, ‖T n x‖ = ‖x‖)
    (n : ℕ) (a : normValuationSubring E) : evalRingHom Rg n (valuationRingToSubring hc T hT a) = T n a := rfl

lemma map_valuationRingToSubring_eq_zero_of_norm_lt_one (hc : IsGrowthUltralimit H t U K Rg π) (T : ∀ n, E →+* H n) (hT : ∀ n x, ‖T n x‖ = ‖x‖)
    (a : normValuationSubring E) (ha : ‖(a : E)‖ < 1) : π (valuationRingToSubring hc T hT a) = 0 :=
  map_eq_zero_of_forall_norm_le_of_lt_one hc.lim hc.tpos hc.t0 _ ‖(a : E)‖ (norm_nonneg _) ha fun n => by
    rw [← evalRingHom_apply, evalRingHom_valuationRingToSubring, hT]

lemma norm_map_valuationRingToSubring_of_norm_eq_one (hc : IsGrowthUltralimit H t U K Rg π) (T : ∀ n, E →+* H n) (hT : ∀ n x, ‖T n x‖ = ‖x‖)
    (a : normValuationSubring E) (ha : ‖(a : E)‖ = 1) : ‖π (valuationRingToSubring hc T hT a)‖ = 1 :=
  norm_map_eq_of_eventually_rpow_eq hc.lim _ 1 (Eventually.of_forall fun n => by
    rw [← evalRingHom_apply, evalRingHom_valuationRingToSubring, hT, ha, Real.one_rpow])

lemma isLocalHom_comp_valuationRingToSubring (hc : IsGrowthUltralimit H t U K Rg π) (T : ∀ n, E →+* H n)
    (hT : ∀ n x, ‖T n x‖ = ‖x‖) : IsLocalHom (π.comp (valuationRingToSubring hc T hT)) := by
  refine ⟨fun a ha => (isUnit_iff_norm_eq_one a).2 ?_⟩
  by_contra hne
  have hlt : ‖(a : E)‖ < 1 := lt_of_le_of_ne (mem_normValuationSubring_iff.1 a.2) hne
  rw [RingHom.comp_apply, map_valuationRingToSubring_eq_zero_of_norm_lt_one hc T hT a hlt] at ha
  exact not_isUnit_zero ha

noncomputable def residueFieldLift (hc : IsGrowthUltralimit H t U K Rg π) (T : ∀ n, E →+* H n)
    (hT : ∀ n x, ‖T n x‖ = ‖x‖) : Desingularization.NonarchimedeanAnalysis.NormResidueField E →+* K :=
  @IsLocalRing.ResidueField.lift _ _ _ _ _ (π.comp (valuationRingToSubring hc T hT)) (isLocalHom_comp_valuationRingToSubring hc T hT)

lemma residueFieldLift_residue (hc : IsGrowthUltralimit H t U K Rg π) (T : ∀ n, E →+* H n) (hT : ∀ n x, ‖T n x‖ = ‖x‖)
    (a : normValuationSubring E) : residueFieldLift hc T hT (IsLocalRing.residue (normValuationSubring E) a) = π (valuationRingToSubring hc T hT a) := rfl

lemma residueFieldLift_comp_residue (hc : IsGrowthUltralimit H t U K Rg π) (T : ∀ n, E →+* H n) (hT : ∀ n x, ‖T n x‖ = ‖x‖) :
    (residueFieldLift hc T hT).comp (IsLocalRing.residue (normValuationSubring E)) = π.comp (valuationRingToSubring hc T hT) := rfl

lemma norm_residueFieldLift_of_ne_zero (hc : IsGrowthUltralimit H t U K Rg π) (T : ∀ n, E →+* H n) (hT : ∀ n x, ‖T n x‖ = ‖x‖)
    (x : Desingularization.NonarchimedeanAnalysis.NormResidueField E) (hx : x ≠ 0) : ‖residueFieldLift hc T hT x‖ = 1 := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  rw [residueFieldLift_residue]
  exact norm_map_valuationRingToSubring_of_norm_eq_one hc T hT a ((residue_ne_zero_iff_norm_eq_one a).1 hx)

end
end Desingularization.SemistableReduction.AdditivePolynomials.PivotBasis
