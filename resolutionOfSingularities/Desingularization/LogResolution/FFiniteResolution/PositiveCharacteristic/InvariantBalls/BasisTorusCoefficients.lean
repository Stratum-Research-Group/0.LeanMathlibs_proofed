import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.MultiplicativeGroupLaw
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.PolydiscBoundedness
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.PowerSeriesCoefficientSubalgebra
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TorusCharacters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j) (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k)

lemma exists_basisTorus_eq_C_mul_oneAddX_zpow (a : Fin (weightRank G)) {l : Fin j → ℤ} {f : K} (hf : f ∈ G.pc l) :
    ∃ n : ℤ, basisTorus G hB a f = C f * ((oneAddX 0 ^ n : (MvPowerSeries (Fin 1) K)ˣ) : MvPowerSeries (Fin 1) K) := by
  by_cases hf0 : f = 0
  · exact ⟨0, by simp [hf0]⟩
  · obtain ⟨n, -, h⟩ := basisTorus_apply_of_mem_component G hB a hf hf0
    exact ⟨n a, h⟩

omit [Algebra k K] in
lemma exists_oneAddX_zpow_eq_map_intCast {σ : Type} (i : σ) (n : ℤ) : ∃ F : MvPowerSeries σ ℤ,
    ((oneAddX i ^ n : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) = MvPowerSeries.map (Int.castRingHom K) F := by
  have hu : IsUnit (1 + X i : MvPowerSeries σ ℤ) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]; simp
  have e : Units.map (MvPowerSeries.map (σ := σ) (Int.castRingHom K)).toMonoidHom hu.unit = oneAddX i := by
    ext1; simp [oneAddX]
  refine ⟨((hu.unit ^ n : (MvPowerSeries σ ℤ)ˣ) : MvPowerSeries σ ℤ), ?_⟩
  rw [← e, ← map_zpow]; rfl

lemma oneAddX_zpow_hasCoeffsIn_bot {σ : Type} (i : σ) (n : ℤ) :
    HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) ((oneAddX i ^ n : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) := by
  obtain ⟨F, hF⟩ := exists_oneAddX_zpow_eq_map_intCast (K := K) i n
  intro d; rw [hF, coeff_map, eq_intCast]; exact intCast_mem _ _

omit hA in
lemma basisTorus_isUnitMultiple_of_isHomogeneous (a : Fin (weightRank G)) (f : K) (hf : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f) : IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) (basisTorus G hB a) f := by
  obtain ⟨l, hl⟩ := hf
  obtain ⟨n, h⟩ := exists_basisTorus_eq_C_mul_oneAddX_zpow G hB a hl
  exact ⟨_, oneAddX_zpow_hasCoeffsIn_bot 0 n, constantCoeff_oneAddX_zpow 0 n, h⟩

lemma exists_algebraMap_eq_coeff_of_hasCoeffsIn_bot {σ : Type} {U : MvPowerSeries σ K} (hU : HasCoeffsIn ((⊥ : Subalgebra k K) : Set K) U) (d : σ →₀ ℕ) :
    ∃ c : k, coeff d U = algebraMap k K c := by
  have := hU d
  rw [SetLike.mem_coe, Algebra.mem_bot (R := k) (A := K)] at this
  obtain ⟨c, hc⟩ := this
  exact ⟨c, hc.symm⟩

include hA in
lemma basisTorus_hasCoeffsIn_of_mem_component (a : Fin (weightRank G)) (S : Subalgebra k K) {l : Fin j → ℤ} {f : K} (hf : f ∈ G.pc l) (hfS : f ∈ S) :
    HasCoeffsIn (S : Set K) (basisTorus G hB a f) := by
  obtain ⟨n, h⟩ := exists_basisTorus_eq_C_mul_oneAddX_zpow G hB a hf
  intro d
  rw [h, coeff_C_mul]
  obtain ⟨c, hc⟩ := exists_algebraMap_eq_coeff_of_hasCoeffsIn_bot (hasCoeffsIn_oneAddX_zpow hA (⊥ : Subalgebra k K) (0 : Fin 1) n) d
  rw [hc]
  exact S.mul_mem hfS (S.algebraMap_mem c)

include hA in
lemma basisTorus_preserves_of_isGradedSubalgebra (a : Fin (weightRank G)) (S : Subalgebra k K) (hS : G.IsGradedSubalgebra S) : Preserves (basisTorus G hB a) (S : Set K) := by
  intro f hf
  have hf' : f ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule S := hS hf
  refine Submodule.iSup_induction (fun l => G.pc l ⊓ Subalgebra.toSubmodule S)
    (motive := fun f => HasCoeffsIn (S : Set K) (basisTorus G hB a f)) hf' ?_ ?_ ?_
  · intro l x hx
    exact basisTorus_hasCoeffsIn_of_mem_component G hA hB a S hx.1 hx.2
  · intro d; simp [S.zero_mem]
  · intro x y hx hy d
    rw [map_add, map_add]; exact S.add_mem (hx d) (hy d)
end

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j) (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k)

lemma isRationalModulo_C_mul_oneAddX_zpow (A : Subalgebra k K) (t f : K) (hf : f ∈ A) (n : ℤ) :
    IsRationalModulo (A : Set K) t (C f * ((oneAddX (K := K) (0 : Fin 1) ^ n : (MvPowerSeries (Fin 1) K)ˣ) : MvPowerSeries (Fin 1) K)) := by
  classical
  have hX1 : ((1 + MvPolynomial.X 0 : MvPolynomial (Fin 1) K) : MvPowerSeries (Fin 1) K) = 1 + X 0 := by
    rw [MvPolynomial.coe_add, MvPolynomial.coe_one, MvPolynomial.coe_X]
  have hXA : (X 0 : MvPowerSeries (Fin 1) K) ∈ MoveAlgebraicity.mvPowerSeriesCoeffIn A (Fin 1) := fun d => by
    rw [coeff_X]; split_ifs
    · exact A.one_mem
    · exact A.zero_mem
  have hCA : (C f : MvPowerSeries (Fin 1) K) ∈ MoveAlgebraicity.mvPowerSeriesCoeffIn A (Fin 1) := fun d => by
    rw [coeff_C]; split_ifs
    · exact hf
    · exact A.zero_mem
  have hpowA : ∀ m : ℕ, ∀ d, ((1 + MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ m).coeff d ∈ A := fun m =>
    MoveAlgebraicity.coeff_mem_of_coe_mem_mvPowerSeriesCoeffIn A (by
      rw [MvPolynomial.coe_pow, hX1]
      exact (MoveAlgebraicity.mvPowerSeriesCoeffIn A (Fin 1)).pow_mem ((MoveAlgebraicity.mvPowerSeriesCoeffIn A (Fin 1)).add_mem (MoveAlgebraicity.mvPowerSeriesCoeffIn A (Fin 1)).one_mem hXA) m)
  have hcc : ∀ m : ℕ, ((1 + MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ m).coeff 0 = 1 := fun m => by
    rw [← MvPolynomial.coeff_coe, MvPolynomial.coe_pow, hX1, coeff_zero_eq_constantCoeff_apply, map_pow,
      constantCoeff_one_add_X, one_pow]
  have hone : ∀ d, (1 : MvPolynomial (Fin 1) K).coeff d ∈ A := fun d => by
    rw [MvPolynomial.coeff_one]; split_ifs
    · exact A.one_mem
    · exact A.zero_mem
  have hu : ∀ m : ℕ, ((oneAddX (K := K) (0 : Fin 1) ^ (m : ℤ) : (MvPowerSeries (Fin 1) K)ˣ) : MvPowerSeries (Fin 1) K) =
      (1 + X 0) ^ m := fun m => by rw [zpow_natCast, Units.val_pow_eq_pow_val]; rfl
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    refine ⟨1, MvPolynomial.C f * (1 + MvPolynomial.X 0) ^ m, 0, hone, MoveAlgebraicity.coeff_mem_of_coe_mem_mvPowerSeriesCoeffIn A ?_, by simp,
      fun d => by simp [A.zero_mem], ?_⟩
    · rw [MvPolynomial.coe_mul, MvPolynomial.coe_C, MvPolynomial.coe_pow, hX1]
      exact (MoveAlgebraicity.mvPowerSeriesCoeffIn A (Fin 1)).mul_mem hCA ((MoveAlgebraicity.mvPowerSeriesCoeffIn A (Fin 1)).pow_mem
        ((MoveAlgebraicity.mvPowerSeriesCoeffIn A (Fin 1)).add_mem (MoveAlgebraicity.mvPowerSeriesCoeffIn A (Fin 1)).one_mem hXA) m)
    · rw [hu, MvPolynomial.coe_one, MvPolynomial.coe_mul, MvPolynomial.coe_C, MvPolynomial.coe_pow, hX1]; ring
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
    refine ⟨(1 + MvPolynomial.X 0) ^ m, MvPolynomial.C f, 0, hpowA m, fun d => ?_, hcc m,
      fun d => by simp [A.zero_mem], ?_⟩
    · rw [MvPolynomial.coeff_C]; split_ifs
      · exact hf
      · exact A.zero_mem
    · have e : ((1 + X 0) ^ m : MvPowerSeries (Fin 1) K) *
          ((oneAddX (K := K) (0 : Fin 1) ^ n : (MvPowerSeries (Fin 1) K)ˣ) : MvPowerSeries (Fin 1) K) = 1 := by
        rw [← hu, ← Units.val_mul, ← zpow_add, hm, add_neg_cancel, zpow_zero, Units.val_one]
      rw [MvPolynomial.coe_pow, hX1, MvPolynomial.coe_C, mul_zero]
      linear_combination (C f : MvPowerSeries (Fin 1) K) * e

lemma basisTorus_isRationalModulo (a : Fin (weightRank G)) (S : Subalgebra k K) (hS : G.IsGradedSubalgebra S) (t : K) :
    ∀ f ∈ S, IsRationalModulo (S : Set K) t (basisTorus G hB a f) := by
  intro f hf
  have hf' : f ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule S := hS hf
  refine Submodule.iSup_induction (fun l => G.pc l ⊓ Subalgebra.toSubmodule S)
    (motive := fun f => IsRationalModulo (S : Set K) t (basisTorus G hB a f)) hf' ?_ ?_ ?_
  · intro l x hx
    obtain ⟨n, h⟩ := exists_basisTorus_eq_C_mul_oneAddX_zpow G hB a hx.1
    rw [h]; exact isRationalModulo_C_mul_oneAddX_zpow S t x hx.2 n
  · rw [map_zero]
    have := isRationalModulo_C_mul_oneAddX_zpow S t 0 S.zero_mem 0
    rwa [map_zero, zero_mul] at this
  · intro x y hx hy
    rw [map_add]; exact MoveAlgebraicity.isRationalModulo_add S hx hy

include hA in
lemma basisTorus_isCarriedBy [Desingularization.LogResolution.FFiniteCharPos k] (a : Fin (weightRank G)) (S R : Subalgebra k K) (hS : G.IsGradedSubalgebra S) (hSR : S ≤ R) :
    IsCarriedBy R S (basisTorus G hB a) := by
  refine ⟨hSR, basisTorus_preserves_of_isGradedSubalgebra G hA hB a S hS,
    ⟨0, S.zero_mem, ⟨R.zero_mem, fun h => h.2.1 rfl⟩, fun f hf n => basisTorus_isRationalModulo G hB a S hS _ f hf, fun c =>
      ⟨0, fun d => by simp [S.zero_mem], by rw [basisTorus_apply_of_mem_degreeZeroAdjoin G hB a _ ((degreeZeroAdjoin G).algebraMap_mem c)]; simp⟩⟩, ?_⟩
  have etop : ((⊤ : Subalgebra k K) : Set K) = Set.univ := Algebra.coe_top
  have hp : 1 < ringExpChar K := by rw [Desingularization.LogResolution.ringExpChar_eq_of_algebra k K]; exact Desingularization.LogResolution.FFiniteCharPos.pos
  refine ⟨⋃ l, (G.pc l : Set K), ⟨hp, fun _ _ => Algebra.mem_top, fun f _ => ?_⟩, ?_⟩
  · set T := Subring.closure ({x | ∃ g ∈ (⊤ : Subalgebra k K), x = g ^ ringExpChar K} ∪ ⋃ l, (G.pc l : Set K))
    have hsum : ∀ x ∈ ⨆ l, G.pc l, x ∈ T := fun x hx => by
      refine Submodule.iSup_induction G.pc (motive := fun x => x ∈ T) hx ?_ T.zero_mem ?_
      · intro l y hy; exact Subring.subset_closure (Or.inr (Set.mem_iUnion.2 ⟨l, hy⟩))
      · intro y z hy hz; exact T.add_mem hy hz
    obtain ⟨x, hx, y, hy, hy0, rfl⟩ := G.frac f
    obtain ⟨q, hq⟩ : ∃ q, ringExpChar K = q + 1 := ⟨ringExpChar K - 1, by omega⟩
    have e : x / y = x * y ^ q * y⁻¹ ^ ringExpChar K := by
      rw [hq, pow_succ, div_eq_mul_inv, mul_assoc, ← mul_assoc (y ^ q), ← mul_pow, mul_inv_cancel₀ hy0, one_pow,
        one_mul]
    rw [e]
    exact T.mul_mem (T.mul_mem (hsum x hx) (T.pow_mem (hsum y hy) _))
      (Subring.subset_closure (Or.inl ⟨y⁻¹, Algebra.mem_top, rfl⟩))
  · intro f hf
    obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hf
    obtain ⟨n, h⟩ := exists_basisTorus_eq_C_mul_oneAddX_zpow G hB a hl
    rw [h]
    have := isRationalModulo_C_mul_oneAddX_zpow (⊤ : Subalgebra k K) 0 f Algebra.mem_top n
    rwa [etop] at this
end

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j) (hB : PowerSeriesHomExtensionLaws k)

lemma toFun_sum_le (η : SeminormPoint k K) (hη : η.R = ⊤) {ι : Type} (s : Finset ι) (x : ι → K) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i ∈ s, η.v (x i) ≤ t) : η.v (∑ i ∈ s, x i) ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have : η.v 0 = 0 := (η.supp 0 η.R.zero_mem).2 (fun h => h.2.1 rfl)
    rw [this]; exact ht
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine (η.add _ (by rw [hη]; trivial) _ (by rw [hη]; trivial)).trans (max_le ?_ ?_)
    · exact h i (Finset.mem_insert_self i s)
    · exact ih fun b hb => h b (Finset.mem_insert_of_mem hb)

lemma basisTorus_isInvariantUnderUnitPolydisc (hGaussBoundRules : GaussBoundRules k) (hA : PowerSeriesMapProperties k) (a : Fin (weightRank G)) (tor : LocalPresentation k K) (hT : IsTorusPresentation G tor) (η : SeminormPoint k K)
    (hη : η.R = ⊤) (hfix : IsInvariantUnderUnitPolydisc η tor.τ) : IsInvariantUnderUnitPolydisc η (basisTorus G hB a) := by
  classical
  let A : Subalgebra k K := Algebra.adjoin k (⋃ l, (G.pc l : Set K))
  have hle : (⨆ l, G.pc l) ≤ Subalgebra.toSubmodule A :=
    iSup_le fun l x hx => Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨l, hx⟩)
  have hsup : ∀ f ∈ A, f ∈ ⨆ l, G.pc l := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hx
      exact (le_iSup G.pc l) hl
    | algebraMap c =>
      refine (le_iSup G.pc 0) ?_
      rw [Algebra.algebraMap_eq_smul_one]; exact (G.pc 0).smul_mem c G.one
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | mul x y _ _ hx hy =>
      refine Submodule.iSup_induction G.pc (motive := fun x => x * y ∈ ⨆ l, G.pc l) hx ?_ (by simp) ?_
      · intro l x' hx'
        refine Submodule.iSup_induction G.pc (motive := fun y => x' * y ∈ ⨆ l, G.pc l) hy ?_ (by simp) ?_
        · intro l' y' hy'; exact (le_iSup G.pc (l + l')) (G.mul _ _ _ _ hx' hy')
        · intro y₁ y₂ h₁ h₂; rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
      · intro x₁ x₂ h₁ h₂; rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  have hloc : IsLocalizationOf A η.R := by
    rw [hη]
    refine ⟨le_top, fun x _ => ?_⟩
    obtain ⟨p, hp, q, hq, hq0, rfl⟩ := G.frac x
    exact ⟨p, hle hp, q, hle hq, ⟨trivial, hq0, trivial⟩, rfl⟩
  refine hGaussBoundRules.frac (basisTorus G hB a) (fun _ => zero_le_one) (isConstantCoeffSection_basisTorus G hB a) hloc fun f hf => ?_
  obtain ⟨g, hg, hgf⟩ := (Submodule.mem_iSup_iff_exists_finsupp G.pc f).1 (hsup f hf)
  have hf' : f = ∑ l ∈ g.support, g l := by rw [← hgf]; rfl
  refine ⟨fun d => by rw [hη]; trivial, fun d => ?_⟩
  rw [hGaussBoundRules.rp_const, one_pow, mul_one]
  have hcomp := UnitPolydiscInvariance.apply_le_apply_sum_of_isInvariantUnderUnitPolydisc hGaussBoundRules G tor hT η hη hfix g.support g (fun l _ => hg l)
  rw [← hf'] at hcomp
  rw [hf', map_sum, map_sum]
  refine toFun_sum_le η hη _ _ (η.nonneg _) fun l hl => ?_
  obtain ⟨n, h⟩ := exists_basisTorus_eq_C_mul_oneAddX_zpow G hB a (hg l)
  rw [h, coeff_C_mul]
  obtain ⟨c, hc⟩ := exists_algebraMap_eq_coeff_of_hasCoeffsIn_bot (hasCoeffsIn_oneAddX_zpow hA (⊥ : Subalgebra k K) (0 : Fin 1) n) d
  rw [hc, η.mul _ (by rw [hη]; trivial) _ (by rw [hη]; trivial)]
  calc η.v (g l) * η.v (algebraMap k K c) ≤ η.v (g l) * 1 :=
        mul_le_mul_of_nonneg_left (η.triv c) (η.nonneg _)
    _ = η.v (g l) := mul_one _
    _ ≤ η.v (∑ l ∈ g.support, g l) := by rw [← hf']; exact hcomp l hl
end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TorusCharacters
