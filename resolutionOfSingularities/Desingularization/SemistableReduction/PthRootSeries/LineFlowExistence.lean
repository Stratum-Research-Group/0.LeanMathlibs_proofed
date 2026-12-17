import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PthRootSeries.FlowMapAdditivity
import Desingularization.SemistableReduction.PthRootSeries.FlowInCoords
import Desingularization.SemistableReduction.PthRootSeries.JacobianOfBetaSeries
import Desingularization.SemistableReduction.PthRootSeries.ConstantOnInitialAdjoin
import Desingularization.SemistableReduction.PthRootSeries.BaseCoordInModel
import Desingularization.SemistableReduction.TaylorPolydiscs.UniqueTaylorMap
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ScaledTaylorSystem
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AffinoidFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}

lemma charP_normedField [CharP k p] : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p

lemma charP_coeffField [CharP k p] (Y : LevelData p η t (j + 1) hj .flat) : CharP Y.T.K' p :=
  charP_of_injective_ringHom (f := (algebraMap k P).codRestrict Y.T.K'
    (fun c => Y.T.le₁ (Y.T.P₀_k c))) (RingHom.injective _) p

lemma exists_pow_prime_pow_eq_of_mem_perfectField (Y : LevelData p η t (j + 1) hj .flat) : ∀ (N : ℕ) (x : P), x ∈ Y.T.P₀ →
    ∃ y ∈ Y.T.P₀, y ^ p ^ N = x
  | 0, x, hx => ⟨x, hx, by simp⟩
  | N + 1, x, hx => by
    obtain ⟨y, hy, hyx⟩ := exists_pow_prime_pow_eq_of_mem_perfectField Y N x hx
    obtain ⟨y', hy', hy'y⟩ := Y.T.P₀_perf y hy
    exact ⟨y', hy', by rw [pow_succ', pow_mul, hy'y, hyx]⟩

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.ScaledTaylorSystem

namespace Desingularization.SemistableReduction.ArtinSchreierDiscs
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.ArtinSchreierDiscs.ScaledTaylorSystem Desingularization.NilpotentDerivations.TaylorFlow

theorem existsLineFlow_of_baseMapHomogeneous {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hBaseMapHomogeneous : BaseMapHomogeneous k p) (hFI : FlatBaseMapEtaleInjective k p) : ExistsLineFlow k p := by
  intro K P _ _ _ _ _ v η n t s j hj hη hF hs Y
  classical
  have := charP_normedField (k := k) (P := P) (p := p)
  have := charP_coeffField Y
  obtain ⟨T, hT, -⟩ := UniversalPolydiscs.existsUniqueTaylorMap (p := p) Y.T.K' (Fin (j + 1)) Y.T.u Y.T.opb
  set u := Y.T.u with hu_def
  have hdec := Y.T.opb.1
  have htayE : Y.tay' = (MvPowerSeries.map Y.T.K'.subtype).comp T := by
    refine Desingularization.NilpotentDerivations.TaylorFlow.ringHom_ext_of_pBasis p u hdec _ _ (fun m => ?_) (fun x => ?_)
    · rw [Y.tay'_u, RingHom.comp_apply, hT.gen, map_add, map_C, map_X]; rfl
    · rw [Y.tay'_c, RingHom.comp_apply, constantCoeff_map, hT.const]; rfl
  have htay : ∀ x, Y.tay' x = MvPowerSeries.map Y.T.K'.subtype (T x) := fun x => by
    rw [htayE]; rfl
  have hdet : (linearPartMatrix T (HasseExpansion.coordInCoeffField Y)).det ≠ 0 := by
    have hc := (constNorm_jacobian_betaSeries hBaseMapHomogeneous hFI v η t s j hj hη hF Y).1
    intro h0; apply hc
    rw [Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, RingHom.map_det, RingHom.mapMatrix_apply]
    have : (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (Y.β' a)).map constantCoeff =
        (linearPartMatrix T (HasseExpansion.coordInCoeffField Y)).map Y.T.K'.subtype := by
      ext a b
      rw [Matrix.map_apply, Matrix.map_apply, Matrix.of_apply, ← coeff_zero_eq_constantCoeff_apply,
        Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, ← HasseExpansion.taylorImmediate_coordInCoeffField Y a, htay, coeff_map, linearPartMatrix, Matrix.of_apply, zero_add]
      simp
    rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  set i₀ : Fin (j + 1) := Fin.last j with hi₀
  set S : Set Y.T.K' := {x | (x : P) ∈ Y.T.P₀} with hSdef
  obtain ⟨lam, κ, c, D, hlS, hlam0, hκ, hκc, hD0, hDE, hED, hb1, hbmax⟩ :=
    exists_inverse_with_exact_convergence_radius (p := p) T hT.const hT.le (HasseExpansion.coordInCoeffField Y) hdet i₀ S (fun r hr => by
      obtain ⟨x, hx, hxr⟩ := Y.T.P₀_onto r hr
      exact ⟨⟨x, Y.T.le₁ hx⟩, hx, hxr⟩)
  have hSp : ∀ x ∈ S, ∀ N, ∃ y : Y.T.K', y ^ p ^ N = x := fun x hx N => by
    obtain ⟨y, hy, hyx⟩ := exists_pow_prime_pow_eq_of_mem_perfectField Y N x hx
    exact ⟨⟨y, Y.T.le₁ hy⟩, Subtype.ext (by simpa using hyx)⟩
  have hTS : ∀ x ∈ S, T x = C x := fun x hx => eq_C_of_forall_exists_pow_eq T hT.const x (hSp x hx)
  set z : Fin (j + 1) → PowerSeries Y.T.K' := fun i => subst (axisLine i₀ c) (D i) with hzdef
  have hz : ∀ i, constantCoeff (z i) = 0 := constantCoeff_subst_axisLine c hD0
  set ψ := flowMap T z hz with hψdef
  have hzc : ∀ i d, PowerSeries.coeff d (z i) = coeff (Finsupp.single i₀ d) (D i) * c ^ d :=
    fun i d => coeff_subst_axisLine i₀ c (D i) d
  have hz1 : ∀ i d, ‖PowerSeries.coeff d (z i)‖ ≤ 1 := by
    intro i d
    rw [hzc]
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd; rw [Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply, hD0]; simp
    · rw [norm_mul, norm_pow]; exact hb1 i d hd
  have hψu : ∀ i, ψ (u i) = PowerSeries.C (u i) + z i := fun i => flowMap_eq_C_add_of_eq_C_add_X z hz (u i) i (hT.gen i)
  have hψu' : ∀ i m, 0 < m → PowerSeries.coeff m (ψ (u i)) = PowerSeries.coeff m (z i) := by
    intro i m hm
    rw [hψu, map_add, PowerSeries.coeff_C, if_neg hm.ne', zero_add]
  have hψu1 : ∀ i m, 0 < m → ‖PowerSeries.coeff m (ψ (u i))‖ ≤ 1 := fun i m hm => by
    rw [hψu' i m hm]; exact hz1 i m
  have hTlam : T lam = C lam := hTS lam hlS
  have htlam : Y.tay' lam = C (lam : P) := by rw [htay, hTlam, map_C]; rfl
  have hψbv : ∀ m, ψ (HasseExpansion.coordInCoeffField Y m) = PowerSeries.C (HasseExpansion.coordInCoeffField Y m) +
      if m = i₀ then PowerSeries.C lam * PowerSeries.X else 0 := fun m =>
    flowMap_subst_axisLine_apply_basis (T := T) (i₀ := i₀) (c := c) hκ hκc hD0 hDE m
  obtain ⟨hφ1, hφ2, hφ3, hφ4⟩ := flowInCoords_spec (p := p) Y.tay' u Y.tay'_c Y.tay'_u Y.tay'_le hdec ψ
    (coeff_zero_flowMap hT.const z hz) hψu1
  have hB : ∀ h ∈ adjoinInitial k t j, η h ∈ Y.T.K' := by
    intro h hh
    apply Y.T.B₀_le h
    rw [Y.B₀_eq]
    have hsub : t '' {m : Fin n | (m : ℕ) < j} ⊆ t '' {m : Fin n | (m : ℕ) < j + 1} :=
      Set.image_mono fun m hm => by
        have hm' : (m : ℕ) < j := hm
        show (m : ℕ) < j + 1
        omega
    have hh' : h ∈ IntermediateField.adjoin k (t '' {m : Fin n | (m : ℕ) < j}) := hh
    exact IntermediateField.adjoin.mono (F := k) (S := t '' {m : Fin n | (m : ℕ) < j}) _ hsub hh'
  refine ⟨{
    lam := lam
    lam_mem := ⟨hlS, hlam0⟩
    ψ := ψ
    const := coeff_zero_flowMap hT.const z hz
    le := norm_coeff_flowMap_le hT.le z hz hz1
    apply_perfect_eq_C := fun x hx => flowMap_eq_C_of_eq_C z hz x (hTS x hx)
    apply_base_eq_C := eq_C_of_mem_adjoinInitial η t j Y.T.K' hB ψ
      (fun c' x hx => flowMap_eq_C_of_eq_C z hz x (hTS x (by show (x : P) ∈ Y.T.P₀; rw [hx]; exact Y.T.P₀_k c')))
      (fun m hm x hx => by
        have hxt : x = HasseExpansion.coordInCoeffField Y ⟨m, by omega⟩ := Subtype.ext (by rw [hx, HasseExpansion.coe_coordInCoeffField]; rfl)
        rw [hxt, hψbv, if_neg (fun h => by
          have := congrArg Fin.val h; simp [hi₀] at this; omega), add_zero])
    mv := fun x hx => by
      have hxt : x = HasseExpansion.coordInCoeffField Y i₀ := Subtype.ext (by rw [hx, HasseExpansion.coe_coordInCoeffField]; rfl)
      rw [hxt, hψbv, if_pos rfl]
    iter := fun x l m => coeff_flowMap_coeff_flowMap_eq_choose_mul T hT.const u hT.gen hdec (HasseExpansion.coordInCoeffField Y) lam κ c hκ hκc hTlam i₀ D hD0
      hDE hED x l m
    max := by
      rintro ⟨r, ρ, hr, hρ, h⟩
      obtain ⟨i, d, hd, hgt⟩ := hbmax r hr
      have := h i d hd
      rw [hψu' i d hd, hzc, norm_mul, norm_pow] at this
      rw [mul_pow, ← mul_assoc] at hgt
      linarith
    φ := flowInCoords Y.tay' ψ u
    flow := ⟨hφ1, hφ2, fun m => by
      rw [← HasseExpansion.taylorImmediate_coordInCoeffField Y m, hφ4, hψbv, map_add, taylorCoeffwise_C]
      split_ifs with hm
      · rw [map_mul, taylorCoeffwise_C, taylorCoeffwise_X, htlam, subst_C]
      · rw [map_zero]⟩
    φ_eq := fun i m I hm => hφ3 i m I hm }⟩

end Desingularization.SemistableReduction.ArtinSchreierDiscs
