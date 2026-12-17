import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LastCoordinate
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GoodReductionLifting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}

structure LiftingData (U : UnitData k p η j) (E : Type u) [Field E] (red : U.O → E) (φ₂ : residue U.K' →+* E) where
  H : U.OO ≃+* U.OO
  iso : ∀ f, ‖H f‖ = ‖f‖
  Θ : Matrix (Fin U.M) (Fin U.M) (integralSubring U)
  hΘ : ∀ a, H (U.jA (coordinates U a)) = ∑ l, U.jO (Θ a l) * U.jA (coordinates U l)
  cc : valuationField U.K' → integralSubring U
  hcc : ∀ a, U.jO (cc a) = H (U.jO (U.taylorExpansion (a : U.K')))
  hcc_red : ∀ a, red (cc a) = φ₂ (IsLocalRing.residue _ a)

variable {U : UnitData k p η j} {E : Type u} [Field E] {red : U.O → E} {φ₂ : residue U.K' →+* E}
  (Dh : LiftingData U E red φ₂)

def LiftingData.generator : Matrix (Fin U.M) (Fin U.M) E := Matrix.of fun a l => red (Dh.Θ a l)

variable (hred : HasGoodReduction U red) (φ₁ : residue U.K' →+* E) (hL : IsValidLastCoordinate U red φ₁)
include hred hL

lemma LiftingData.eval_secondDerivative (Y : MvPolynomial (Fin U.M) (valuationField U.K')) :
    eval₂ (U.jO.comp (integralSubring U).subtype) (fun a => U.jA (coordinates U a)) (twistedSeries Dh.Θ Dh.cc Y) = Dh.H (U.jA (evalAlgebra U Y)) :=
  secondDerivative_eval Dh.H Dh.Θ Dh.cc Dh.hΘ Dh.hcc Y

lemma LiftingData.reduction_secondDerivative (Y : MvPolynomial (Fin U.M) (valuationField U.K')) :
    map (reduceIntegralSubring hred) (twistedSeries Dh.Θ Dh.cc Y) = substitution Dh.generator (map φ₂ (reduceIntegral U.K' Y)) :=
  secondDerivative_reduction Dh.Θ Dh.cc hred φ₂ Dh.hcc_red Y

theorem LiftingData.exists_representation (hI : descendedIdeal U.K' U.x U.I) (G : MvPolynomial (Fin U.M) (residue U.K')) (hG : G ∈ U.I) :
    substitution Dh.generator (map φ₂ G) ∈ U.I.map (map φ₁) := by
  obtain ⟨G', hR, hlt⟩ := (hI.2 G).1 hG
  obtain ⟨Y, rfl, rfl⟩ := mem_integers_of_reduction U.K' hR
  rw [← Dh.reduction_secondDerivative hred φ₁ hL, ← last_mem_ideal hred φ₁ hL, Dh.eval_secondDerivative hred φ₁ hL, Dh.iso]
  refine (norm_algebraInclusion_le U _).trans_lt ?_
  rw [evaluation_coe, evalMod_eq_iff]; exact hlt
end
section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : UnitData k p η j} {E : Type u} [Field E] {red : U.O → E} {φ₂ : residue U.K' →+* E}
  (Dh : LiftingData U E red φ₂) (hred : HasGoodReduction U red) (φ₁ : residue U.K' →+* E) (hL : IsValidLastCoordinate U red φ₁)
  (hφ : ∀ a : valuationField U.K', φ₁ (IsLocalRing.residue _ a) = red (U.taylorExpansion (a : U.K')))
  {CC : Subring P} (hCCA : CC ≤ U.AA) {Cb : Subalgebra (residue U.K') (MvPolynomial (Fin U.M) (residue U.K'))}
  (hCbI : ∀ G ∈ U.I, G ∈ Cb)
  (hCbL : ∀ Gb ∈ Cb, ∃ Y : MvPolynomial (Fin U.M) (valuationField U.K'), reduceIntegral U.K' Y = Gb ∧ ∃ y ∈ CC,
    ‖evalIntegral U.K' U.x Y - y‖ < 1)
  (hcl : ∀ z ∈ CC, ‖z‖ ≤ 1 → ∃ W ∈ Cb, representationRing U.K' U.x U.I z W)
  (hstab : U.stabilizer CC Dh.H)
include hred hL hφ hCCA hCbI hCbL hcl hstab

theorem LiftingData.representation_eq (hI : descendedIdeal U.K' U.x U.I) (W : MvPolynomial (Fin U.M) (residue U.K')) (hW : W ∈ Cb) :
    substitution Dh.generator (map φ₂ W) ∈ Submodule.span E (map φ₁ '' (Cb : Set _)) := by
  obtain ⟨Y, rfl, y, hyC, hy⟩ := hCbL W hW
  have hy1 : ‖y‖ ≤ 1 := by
    have : y = evalIntegral U.K' U.x Y - (evalIntegral U.K' U.x Y - y) := by ring
    rw [this]; exact norm_sub_le_one (norm_evalMod_le U.K' hI.1 Y) hy.le
  obtain ⟨s, c, m, hcm, hlt⟩ := hstab ⟨y, hCCA hyC⟩ hyC hy1
  choose Wk hWk hRk using fun i => hcl (m i) (hcm i).2.1 (hcm i).2.2
  choose Yk hYk1 hYk2 using fun i => (hRk i).2
  let cI : Fin s → integralSubring U := fun i => ⟨c i, (hcm i).1⟩
  let T : MvPolynomial (Fin U.M) (integralSubring U) :=
    twistedSeries Dh.Θ Dh.cc Y - ∑ i, C (cI i) * map (taylorExpansionIntegral U) (Yk i)
  have hT : ‖eval₂ (U.jO.comp (integralSubring U).subtype) (fun a => U.jA (coordinates U a)) T‖ < 1 := by
    simp only [T, eval₂_sub, eval₂_sum, eval₂_mul, eval₂_C, Dh.eval_secondDerivative hred φ₁ hL, eval_taylorExpansion]
    refine combination_eq Dh.H Dh.iso cI ⟨y, hCCA hyC⟩ (evalAlgebra U Y) m (fun i => evalAlgebra U (Yk i)) ?_ (fun i => ?_) hlt
    · push_cast; rw [evaluation_coe, norm_sub_rev]; exact hy
    · push_cast; rw [evaluation_coe, norm_sub_rev]; exact hYk1 i
  have hmem := (last_mem_ideal hred φ₁ hL T).1 hT
  simp only [T, RingHom.map_sub, RingHom.map_finsetSum, map_mul, map_C, Dh.reduction_secondDerivative hred φ₁ hL, map_taylorExpansion hred φ₁ hφ] at hmem
  have e : substitution Dh.generator (map φ₂ (reduceIntegral U.K' Y)) =
      (substitution Dh.generator (map φ₂ (reduceIntegral U.K' Y)) - ∑ i, C (reduceIntegralSubring hred (cI i)) * map φ₁ (reduceIntegral U.K' (Yk i))) +
        ∑ i, C (reduceIntegralSubring hred (cI i)) * map φ₁ (reduceIntegral U.K' (Yk i)) := by ring
  rw [e]
  refine Submodule.add_mem _ (map_le_span_coeffs φ₁ U.I Cb hCbI _ hmem) (Submodule.sum_mem _ fun i _ => ?_)
  rw [← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨reduceIntegral U.K' (Yk i), ?_, rfl⟩)
  have : reduceIntegral U.K' (Yk i) = Wk i - (Wk i - reduceIntegral U.K' (Yk i)) := by ring
  rw [SetLike.mem_coe, this]
  exact Cb.sub_mem (hWk i) (hCbI _ (hYk2 i))
end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GoodReductionLifting
