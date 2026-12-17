import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.WallDescentConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

lemma hasCoeffsIn_mul {S₀ : Type*} [CommSemiring S₀] [Algebra S₀ K] {L : Subalgebra S₀ K} {F G : MvPowerSeries σ K}
    (hF : HasCoeffsIn (L : Set K) F) (hG : HasCoeffsIn (L : Set K) G) : HasCoeffsIn (L : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ fun x _ => Subalgebra.mul_mem _ (hF _) (hG _)

lemma hasCoeffsIn_one {S₀ : Type*} [CommSemiring S₀] [Algebra S₀ K] (L : Subalgebra S₀ K) : HasCoeffsIn (L : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split_ifs
  · exact L.one_mem
  · exact L.zero_mem

lemma hasCoeffsIn_pow {S₀ : Type*} [CommSemiring S₀] [Algebra S₀ K] {L : Subalgebra S₀ K} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (L : Set K) F) (n : ℕ) :
    HasCoeffsIn (L : Set K) (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hasCoeffsIn_one L
  | succ n ih => rw [pow_succ]; exact hasCoeffsIn_mul ih hF

lemma hasCoeffsIn_map_algebraMap (L : Subalgebra k K) (U : MvPowerSeries σ k) :
    HasCoeffsIn (L : Set K) (MvPowerSeries.map (algebraMap k K) U) := by
  intro d
  rw [coeff_map]
  exact L.algebraMap_mem _

lemma exists_expansion_eq_C_mul_map_of_mem_component {j : ℕ} {G : TorusGrading vk K j} {p : LocalPresentation vk K} (hp : IsTorusPresentation G p) (l : Fin j → ℤ) (f : K)
    (hf : f ∈ G.pc l) : ∃ U : MvPowerSeries (Fin p.N) k, p.τ f = C f * MvPowerSeries.map (algebraMap k K) U := by
  obtain ⟨_, _, h, hτ⟩ := hp
  have e := hτ l f hf
  let Pk : MvPowerSeries (Fin p.N) k := ∏ i : Fin p.N, (1 + X i) ^ (-l (Fin.cast h i)).toNat
  let Qk : MvPowerSeries (Fin p.N) k := ∏ i : Fin p.N, (1 + X i) ^ (l (Fin.cast h i)).toNat
  have hP : MvPowerSeries.map (algebraMap k K) Pk = ∏ i : Fin p.N, (1 + X i) ^ (-l (Fin.cast h i)).toNat := by
    simp [Pk]
  have hQ : MvPowerSeries.map (algebraMap k K) Qk = ∏ i : Fin p.N, (1 + X i) ^ (l (Fin.cast h i)).toNat := by
    simp [Qk]
  have hc : constantCoeff Pk ≠ 0 := by simp [Pk]
  refine ⟨Qk * Pk⁻¹, ?_⟩
  have h1 : MvPowerSeries.map (algebraMap k K) Pk * MvPowerSeries.map (algebraMap k K) Pk⁻¹ = 1 := by
    rw [← map_mul, MvPowerSeries.mul_inv_cancel _ hc, map_one]
  calc p.τ f = p.τ f * (MvPowerSeries.map (algebraMap k K) Pk * MvPowerSeries.map (algebraMap k K) Pk⁻¹) := by
        rw [h1, mul_one]
    _ = (p.τ f * ∏ i : Fin p.N, (1 + X i) ^ (-l (Fin.cast h i)).toNat) *
          MvPowerSeries.map (algebraMap k K) Pk⁻¹ := by rw [hP, mul_assoc]
    _ = C f * MvPowerSeries.map (algebraMap k K) (Qk * Pk⁻¹) := by rw [e, map_mul, hQ, mul_assoc]
end

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type}

def IsAdmissible (i : K →ₐ[k] K') (μ : K') (τ : K' →ₐ[k] MvPowerSeries σ K') : Prop :=
  (∀ g, HasCoeffsIn (i.range : Set K') (τ (i g))) ∧ ∃ U, HasCoeffsIn (i.range : Set K') U ∧ τ μ = C μ * U

lemma hasCoeffsIn_weightIdeal_of_eq_mul_pow {i : K →ₐ[k] K'} {μ : K'} {τ : K' →ₐ[k] MvPowerSeries σ K'} (hA : IsAdmissible i μ τ)
    {R : Subalgebra vk.integer K'} (hR : MapsCoeffsInto τ (R : Set K')) (l : ℕ) {f : K'} (hf : f ∈ R) (g : K)
    (hfg : f = i g * μ ^ l) : HasCoeffsIn (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.weightIdeal i μ l R) (τ f) := by
  obtain ⟨hg, U, hU, hμ⟩ := hA
  intro d
  have hin : coeff d (τ f) ∈ R := hR f hf d
  have e : τ f = C (μ ^ l) * (τ (i g) * U ^ l) := by
    rw [hfg, map_mul, map_pow, hμ, mul_pow, ← map_pow]; ring
  have h2 : coeff d (τ (i g) * U ^ l) ∈ (i.range : Set K') := hasCoeffsIn_mul (hg g) (hasCoeffsIn_pow hU l) d
  obtain ⟨h, hh⟩ := (AlgHom.mem_range i).mp h2
  apply Submodule.subset_span
  refine ⟨hin, h, ?_⟩
  rw [e, coeff_C_mul, ← hh]; ring

lemma mapsCoeffsInto_weightIdeal (hK : CoeffPreservationProperties vk) {i : K →ₐ[k] K'} {μ : K'} {τ : K' →ₐ[k] MvPowerSeries σ K'} (hA : IsAdmissible i μ τ)
    {R : Subalgebra vk.integer K'} (hR : MapsCoeffsInto τ (R : Set K')) (l : ℕ) : MapsCoeffsInto τ (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.weightIdeal i μ l R) := by
  intro f hf
  exact hK.kspan τ hR (fun f (hf : f ∈ {x : K' | x ∈ R ∧ ∃ g, x = i g * μ ^ l}) =>
    hasCoeffsIn_weightIdeal_of_eq_mul_pow hA hR l hf.1 hf.2.choose hf.2.choose_spec) f hf

lemma mapsCoeffsInto_torificIdeal (hK : CoeffPreservationProperties vk) {i : K →ₐ[k] K'} {μ : K'} {τ : K' →ₐ[k] MvPowerSeries σ K'} (hA : IsAdmissible i μ τ)
    {R : Subalgebra vk.integer K'} (hR : MapsCoeffsInto τ (R : Set K')) (M : ℕ) : MapsCoeffsInto τ (torificIdeal i μ M R) := by
  classical
  intro f hf
  refine hK.kspan τ hR ?_ f hf
  rintro _ ⟨a, ha, rfl⟩ d
  rw [map_prod, coeff_prod]
  show _ ∈ ((Submodule.span R _ : Submodule R K') : Set K')
  refine Submodule.sum_mem _ fun x _ => Submodule.subset_span
    ⟨fun l => coeff (x l) (τ (a l)), fun l => mapsCoeffsInto_weightIdeal hK hA hR l.1 (a l) (ha l) (x l), rfl⟩

lemma hasCoeffsIn_range_expansion_of_components (hS : CoeffSpanProperties vk) (i : K →ₐ[k] K') (τ : K' →ₐ[k] MvPowerSeries σ K')
    (h0 : ∀ f, constantCoeff (τ f) = f) {j : ℕ} (G : TorusGrading vk K j)
    (hG : ∀ l, ∀ a ∈ G.pc l, HasCoeffsIn (i.range : Set K') (τ (i a))) :
    ∀ g, HasCoeffsIn (i.range : Set K') (τ (i g)) := by
  have hS' : ∀ x ∈ ⨆ l, G.pc l, HasCoeffsIn (i.range : Set K') (τ (i x)) := fun x hx =>
    Submodule.iSup_induction _ (motive := fun x => HasCoeffsIn (i.range : Set K') (τ (i x))) hx hG
      (by intro d; simp) (fun x y hx hy d => by
        rw [map_add, map_add, map_add]; exact Subalgebra.add_mem _ (hx d) (hy d))
  intro g
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac g
  have hib : i b ≠ 0 := (map_ne_zero i).mpr hb0
  obtain ⟨hinv, hmul⟩ := hS.coefIn_inv (R := i.range.restrictScalars vk.integer) (hS' b hb)
    ⟨by rw [h0]; exact AlgHom.mem_range_self i b, by rw [h0]; exact hib,
      by rw [h0, ← map_inv₀]; exact AlgHom.mem_range_self i _⟩
  have e : τ (i b⁻¹) = (τ (i b))⁻¹ := by
    have h1 : τ (i b) * τ (i b⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hb0, map_one, map_one]
    calc τ (i b⁻¹) = (τ (i b))⁻¹ * (τ (i b) * τ (i b⁻¹)) := by
          rw [← mul_assoc, mul_comm _ (τ (i b)), hmul, one_mul]
      _ = _ := by rw [h1, mul_one]
  rw [div_eq_mul_inv, map_mul, map_mul, e]
  have hinv' : HasCoeffsIn (i.range : Set K') (τ (i b))⁻¹ := hinv
  exact hasCoeffsIn_mul (hS' a ha) hinv'
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificIdeals
