import Foliation.AllRanks.Local.TerminalCase.TerminalDerivationOnClosure
import Foliation.AllRanks.Local.GradedData.GradedFrameDerivations

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition SplittingOperator Local.Statement Splitting Statement Curves.LocalToGlobal StrictHenselianSetting GradedData RuleLists TowerCharts Foliation.Statement TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem derivation_finsetSum_apply {A : Type*} [CommRing A] [Algebra k A] {ι : Type*} (s : Finset ι)
    (f : ι → Derivation k A A) (a : A) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

section Basics

theorem matrix_sum_smul_apply {n ι : Type*} [Fintype ι] (c : ι → Ω) (B : ι → Matrix n n Ω) (a b : n) :
    (∑ m, c m • B m) a b = ∑ m, c m * B m a b := by
  simp [Matrix.sum_apply]

variable {S : StrictHenselianSetting k Ω E}

theorem ev_finsetSum (hS : S.IsStandardRings) {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, f i ∈ S.strictHenselization) :
    S.residueEval (∑ i ∈ s, f i) = ∑ i ∈ s, S.residueEval (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CodimOne.CurvesInputs.ev_zero_of_isStdRg hS
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      hS.residueEval_add _ (hf i (Finset.mem_insert_self _ _)) _
        (S.strictHenselization.sum_mem fun x hx => hf x (Finset.mem_insert_of_mem hx)),
      ih fun x hx => hf x (Finset.mem_insert_of_mem hx)]

theorem nC_eq (hle : S.numRoots ≤ S.dim) (l : Fin (S.dim - S.numRoots)) : completionParam S l = S.regularParams ⟨S.numRoots + l, by omega⟩ := by
  unfold completionParam boundaryNat; rw [dif_pos]

theorem sum_mul_nC (hle : S.numRoots ≤ S.dim) (f : Fin (S.dim - S.numRoots) → E) :
    ∑ l, f l * completionParam S l =
      ∑ i : Fin S.dim, S.regularParams i * (if h : S.numRoots ≤ (i : ℕ) then f ⟨i - S.numRoots, by omega⟩ else 0) := by
  classical
  let g : Fin (S.dim - S.numRoots) → Fin S.dim := fun l => ⟨S.numRoots + l, by omega⟩
  have hg : Function.Injective g := fun a b h => Fin.ext (by simpa [g] using congrArg Fin.val h)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g)) ?_,
    Finset.sum_image (fun a _ b _ h => hg h)]
  · refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : S.numRoots ≤ ((g l : Fin S.dim) : ℕ) := by simp [g]
    rw [dif_pos h1, nC_eq hle]
    have e2 : f ⟨((g l : Fin S.dim) : ℕ) - S.numRoots, by simp [g]⟩ = f l := congrArg f (Fin.ext (by simp [g]))
    rw [e2, mul_comm]
  · intro i _ hi
    rw [dif_neg, mul_zero]
    intro h; apply hi
    exact Finset.mem_image.mpr ⟨⟨i - S.numRoots, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [g]; omega)⟩

end Basics

section Term

variable {S : StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ] {TS : TerminalSettingData S Ξ}

theorem frameDeriv_apply (j : Fin TS.ρ) (w : E) : TS.frameDeriv j w = S.liftedMonomial (TS.frame.frameExponent j) * ∑ l, TS.frameLift j l * TS.derivBasis l w := by
  simp only [TerminalSettingData.frameDeriv, Derivation.smul_apply, smul_eq_mul, derivation_finsetSum_apply]

theorem coefficientFieldLifts_of_toIsStandardRings (hS : S.IsStandardRings) : CoefficientFieldLifts S :=
  coefficientFieldLifts_of_isHenselizationAt_of_isStdRg hS regularSystemOfParametersAlgebraicIndependent (CodimOne.CurvesInputs.isHenselizationAt_Osh_adjoin_coefficientFieldAndParams hS)

theorem X_gam_mem_Osh (hT : TS.IsTerminalSettingData) (j : Fin TS.ρ) : S.liftedMonomial (TS.frame.frameExponent j) ∈ S.strictHenselization :=
  (CodimOne.CurvesInputs.X_mem_liftFieldAlgClosure_of_coefficientFieldLifts_of_isStdRg hT.isStdG.toIsStandardRings (coefficientFieldLifts_of_toIsStandardRings hT.isStdG.toIsStandardRings) (hT.isTerminalFrame.frameExponent_mem_divisibleValueGroup j)).1

theorem ev_X_eq_xpow (hT : TS.IsTerminalSettingData) (j : Fin TS.ρ) : S.residueEval (S.liftedMonomial (TS.frame.frameExponent j)) = S.frame.valuePow (TS.frame.frameExponent j) :=
  CodimOne.CurvesInputs.ev_X_of_coefficientFieldLifts_of_isStdRg hT.isStdG.toIsStandardRings (coefficientFieldLifts_of_toIsStandardRings hT.isStdG.toIsStandardRings) (hT.isTerminalFrame.frameExponent_mem_divisibleValueGroup j)

theorem h_mem_boundaryNormalization (hT : TS.IsTerminalSettingData) (j l : Fin TS.ρ) : TS.frameLift j l ∈ S.kummerNormalization :=
  o_le_oSharp_of_isStdRg hT.isStdG.toIsStandardRings (hT.frameLift_ev j l).1

theorem h_mem_Osh (hT : TS.IsTerminalSettingData) (j l : Fin TS.ρ) : TS.frameLift j l ∈ S.strictHenselization := hT.isStdG.toIsStandardRings.kummerNormalization_le (h_mem_boundaryNormalization hT j l)

theorem frameDeriv_mem_Osh_of_mem_boundaryNormalization (hT : TS.IsTerminalSettingData) (j : Fin TS.ρ) {w : E} (hw : w ∈ S.kummerNormalization) :
    TS.frameDeriv j w ∈ S.strictHenselization ∧ S.residueEval (TS.frameDeriv j w) = TS.frame.scaledFrameAnchor S.frame j (S.residueEval w) := by
  have hS := hT.isStdG.toIsStandardRings
  have hXw : ∀ m, TS.derivBasis m w ∈ S.strictHenselization := fun m => hS.kummerNormalization_le (hT.anchor_eq_ev m w hw).1
  have hterm : ∀ m, TS.frameLift j m * TS.derivBasis m w ∈ S.strictHenselization := fun m => S.strictHenselization.mul_mem (h_mem_Osh hT j m) (hXw m)
  have hsum : ∑ m, TS.frameLift j m * TS.derivBasis m w ∈ S.strictHenselization := S.strictHenselization.sum_mem fun m _ => hterm m
  rw [frameDeriv_apply]
  refine ⟨S.strictHenselization.mul_mem (X_gam_mem_Osh hT j) hsum, ?_⟩
  rw [hS.residueEval_mul _ (X_gam_mem_Osh hT j) _ hsum, ev_finsetSum hS _ _ fun m _ => hterm m, ev_X_eq_xpow hT j, scaledFrameAnchor_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hS.residueEval_mul _ (h_mem_Osh hT j m) _ (hXw m), (hT.frameLift_ev j m).2.1, ← (hT.anchor_eq_ev m w hw).2]
  ring

theorem sum_h_smul_X_isLogDerivation (hT : TS.IsTerminalSettingData) (j : Fin TS.ρ) : IsLogDerivation S (∑ l, TS.frameLift j l • TS.derivBasis l) := by
  have hS := hT.isStdG.toIsStandardRings
  refine ⟨fun w hw => ?_, fun i hi => ?_⟩
  · rw [derivation_finsetSum_apply]
    exact S.kummerNormalization.sum_mem fun l _ => by
      rw [Derivation.smul_apply, smul_eq_mul]
      exact S.kummerNormalization.mul_mem (h_mem_boundaryNormalization hT j l) ((hT.derivBasis_mem l).2.1 w hw)
  · choose g hg hge using fun l => (hT.derivBasis_mem l).2.2 i hi
    refine ⟨∑ l, TS.frameLift j l * g l, S.kummerNormalization.sum_mem fun l _ => S.kummerNormalization.mul_mem (h_mem_boundaryNormalization hT j l) (hg l), ?_⟩
    rw [derivation_finsetSum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Derivation.smul_apply, smul_eq_mul, hge l]; ring

theorem frameDeriv_inHenselLogDerivations (hT : TS.IsTerminalSettingData) (j : Fin TS.ρ) : InHenselLogDerivations S (TS.frameDeriv j) :=
  ⟨_, X_gam_mem_Osh hT j, _, sum_h_smul_X_isLogDerivation hT j, rfl⟩

theorem derivParam_frameDeriv_expansion (hT : TS.IsTerminalSettingData) (j : Fin TS.ρ) (l : Fin S.dim) (hl : S.numRoots ≤ (l : ℕ)) :
    ∃ c : Fin S.dim → E, (∀ i, c i ∈ S.strictHenselization) ∧ Statement.derivParam S (TS.frameDeriv j) l = ∑ i, S.regularParams i * c i ∧
      ∀ (l₀ l' : Fin (S.dim - S.numRoots)) (i : Fin S.dim), (l : ℕ) = S.numRoots + l₀ → (i : ℕ) = S.numRoots + l' →
        S.residueEval (c i) = TS.toCoordData.module₂.connMatrixAt (TS.frame.scaledFrameMatrix S.frame j) l₀ l' := by
  classical
  have hS := hT.isStdG.toIsStandardRings
  have hle : S.numRoots ≤ S.dim := hS.numRoots_le
  set l0 : Fin (S.dim - S.numRoots) := ⟨l - S.numRoots, by omega⟩ with hl0
  have hnl : completionParam S l0 = S.regularParams l := by rw [nC_eq hle]; congr 1; ext; simp [hl0]; omega
  choose bb hbb hXb hbbev using fun m => hT.connection₂_spec m l0
  choose cc bq hcc hbq hcceq using fun m => hXb m

  let C : Fin TS.ρ → Fin S.dim → E := fun m i =>
    (if h : S.numRoots ≤ (i : ℕ) then bb m ⟨i - S.numRoots, by omega⟩ else 0) + ∑ a', cc m i a' * S.regularParams a' +
      (if (i : ℕ) < S.numRoots then bq m i else 0)
  have hnOsh : ∀ i, S.regularParams i ∈ S.strictHenselization := fun i => hS.kummerNormalization_le (hS.regularParams_mem i)
  have hC : ∀ m i, C m i ∈ S.strictHenselization := by
    intro m i
    refine S.strictHenselization.add_mem (S.strictHenselization.add_mem ?_ (S.strictHenselization.sum_mem fun a' _ =>
      S.strictHenselization.mul_mem (hS.kummerNormalization_le (hcc m i a')) (hnOsh a'))) ?_
    · split_ifs
      · exact hS.kummerNormalization_le (hbb m _)
      · exact S.strictHenselization.zero_mem
    · split_ifs
      · exact hS.kummerNormalization_le (hbq m i)
      · exact S.strictHenselization.zero_mem
  have hXm : ∀ m, TS.derivBasis m (S.regularParams l) = ∑ i, S.regularParams i * C m i := by
    intro m
    have e1 := hcceq m
    rw [hnl] at e1
    rw [sub_eq_iff_eq_add] at e1
    rw [e1, sum_mul_nC hle]
    simp only [C, mul_add, Finset.sum_add_distrib]
    have e2 : ∑ a, ∑ a', cc m a a' * S.regularParams a * S.regularParams a' = ∑ i, S.regularParams i * ∑ a', cc m i a' * S.regularParams a' := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a' _ => by ring
    have e3 : (∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then bq m i * S.regularParams i else 0) =
        ∑ i, S.regularParams i * (if (i : ℕ) < S.numRoots then bq m i else 0) :=
      Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [e2, e3]; ring
  let c : Fin S.dim → E := fun i => S.liftedMonomial (TS.frame.frameExponent j) * ∑ m, TS.frameLift j m * C m i
  have hcOsh : ∀ i, c i ∈ S.strictHenselization := fun i =>
    S.strictHenselization.mul_mem (X_gam_mem_Osh hT j) (S.strictHenselization.sum_mem fun m _ => S.strictHenselization.mul_mem (h_mem_Osh hT j m) (hC m i))
  refine ⟨c, hcOsh, ?_, ?_⟩
  · show TS.frameDeriv j (S.regularParams l) = _
    rw [frameDeriv_apply]
    simp only [hXm, c, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring
  · intro l₀ l' i hl₀ hi
    have hl₀' : l0 = l₀ := Fin.ext (by simp [hl0]; omega)
    subst hl₀'
    have hri : S.numRoots ≤ (i : ℕ) := by omega
    have hCev : ∀ m, S.residueEval (C m i) = TS.connMatrix₂ m l0 l' := by
      intro m
      have hcc' : ∀ a', cc m i a' * S.regularParams a' ∈ S.strictHenselization := fun a' =>
        S.strictHenselization.mul_mem (hS.kummerNormalization_le (hcc m i a')) (hnOsh a')
      have hA : (if h : S.numRoots ≤ (i : ℕ) then bb m ⟨i - S.numRoots, by omega⟩ else 0) = bb m l' := by
        rw [dif_pos hri]; congr 1; ext; simp; omega
      have hB : (if (i : ℕ) < S.numRoots then bq m i else 0) = 0 := if_neg (by omega)
      simp only [C]
      rw [hA, hB, add_zero, hS.residueEval_add _ (hS.kummerNormalization_le (hbb m l')) _ (S.strictHenselization.sum_mem fun a' _ => hcc' a'),
        ev_finsetSum hS _ _ fun a' _ => hcc' a', hbbev m l']
      have : ∀ a', S.residueEval (cc m i a' * S.regularParams a') = 0 := fun a' => by
        rw [hS.residueEval_mul _ (hS.kummerNormalization_le (hcc m i a')) _ (hnOsh a'), ev_n_eq_zero_of_isStdRg hS, mul_zero]
      simp [this]
    have hterm : ∀ m, TS.frameLift j m * C m i ∈ S.strictHenselization := fun m => S.strictHenselization.mul_mem (h_mem_Osh hT j m) (hC m i)
    simp only [c]
    rw [hS.residueEval_mul _ (X_gam_mem_Osh hT j) _ (S.strictHenselization.sum_mem fun m _ => hterm m), ev_finsetSum hS _ _ fun m _ => hterm m,
      ev_X_eq_xpow hT j]
    have hBX : TS.toCoordData.module₂.connMatrixAt (TS.frame.scaledFrameMatrix S.frame j) l0 l' =
        ∑ m, S.frame.valuePow (TS.frame.frameExponent j) * TS.frame.frameMatrix j m * TS.connMatrix₂ m l0 l' := by
      exact matrix_sum_smul_apply (fun m => TS.frame.scaledFrameMatrix S.frame j m) (fun m => TS.connMatrix₂ m) l0 l'
    rw [hBX, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hS.residueEval_mul _ (h_mem_Osh hT j m) _ (hC m i), hCev m, (hT.frameLift_ev j m).2.1]
    show _ = _ * TS.connMatrix₂ m l0 l'
    ring

theorem residueCoordLift_mem_O_and_inv (hS : S.IsStandardRings) (p : S.CoordIndex) : S.residueCoordLift p ∈ S.localRing ∧ (S.residueCoordLift p)⁻¹ ∈ S.localRing := by
  obtain ⟨a, b, ha, hb, he⟩ := hS.residueCoordLift_fraction p
  constructor
  · show S.residueCoordLift p ∈ (S.localRing : Set E)
    rw [hS.localRing_eq]; exact ⟨a, b, hb, he⟩
  · show (S.residueCoordLift p)⁻¹ ∈ (S.localRing : Set E)
    rw [hS.localRing_eq]; exact ⟨b, a, ha, by rw [he, inv_div]⟩

theorem ev_residueCoordLift (hS : S.IsStandardRings) (p : S.CoordIndex) : S.residueEval (S.residueCoordLift p) = S.residueCoord p := by
  rw [hS.residueEval_eq_residueMap _ (residueCoordLift_mem_O_and_inv hS p).1, hS.residueMap_residueCoordLift]

theorem ev_derivCoordCoeff_frameDeriv (hT : TS.IsTerminalSettingData) (j : Fin TS.ρ) (p : S.CoordIndex) :
    S.residueEval (Statement.derivCoordCoeff S (TS.frameDeriv j) p) = TS.frame.scaledFrameAnchor S.frame j (S.residueCoord p) / frameSelfFactor S p := by
  have hS := hT.isStdG.toIsStandardRings
  have hO := residueCoordLift_mem_O_and_inv hS p
  have hsh : S.residueCoordLift p ∈ S.kummerNormalization := o_le_oSharp_of_isStdRg hS hO.1
  have hF := frameDeriv_mem_Osh_of_mem_boundaryNormalization hT j hsh
  rw [ev_residueCoordLift hS p] at hF
  rcases p with i | q | p
  · have hinv : (S.monomialCoordLift i)⁻¹ ∈ S.strictHenselization := o_le_strictHensel_of_isStdRg hS hO.2
    have hlx : S.monomialCoordLift i ∈ S.strictHenselization := o_le_strictHensel_of_isStdRg hS hO.1
    have hne : S.monomialCoordLift i ≠ 0 := by
      obtain ⟨a, b, ha, hb, he⟩ := hS.residueCoordLift_fraction (Sum.inl i)
      have ha0 : (a : E) ≠ 0 := fun h => ha (by rw [show a = 0 from Subtype.ext h]; exact S.centrePrime.zero_mem)
      have hb0 : (b : E) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact S.centrePrime.zero_mem)
      show S.residueCoordLift (Sum.inl i) ≠ 0
      rw [he]; exact div_ne_zero ha0 hb0
    have hev1 : S.residueEval (S.monomialCoordLift i) * S.residueEval (S.monomialCoordLift i)⁻¹ = 1 := by
      rw [← hS.residueEval_mul _ hlx _ hinv, mul_inv_cancel₀ hne, CodimOne.CurvesInputs.ev_one_of_isStdRg hS]
    have hF' : TS.frameDeriv j (S.monomialCoordLift i) ∈ S.strictHenselization ∧
        S.residueEval (TS.frameDeriv j (S.monomialCoordLift i)) = TS.frame.scaledFrameAnchor S.frame j (S.residueCoord (Sum.inl i)) := hF
    show S.residueEval (TS.frameDeriv j (S.monomialCoordLift i) / S.monomialCoordLift i) = _ / frameSelfFactor S (Sum.inl i)
    rw [div_eq_mul_inv, hS.residueEval_mul _ hF'.1 _ hinv, hF'.2, eq_inv_of_mul_eq_one_right hev1]
    have hx : S.residueEval (S.monomialCoordLift i) = S.residueCoord (Sum.inl i) := ev_residueCoordLift hS (Sum.inl i)
    rw [hx]; simp [frameSelfFactor, div_eq_mul_inv]
  · have hx : frameSelfFactor S (Sum.inr (Sum.inl q)) = 1 := rfl
    show S.residueEval (TS.frameDeriv j (S.residueCoordLift (Sum.inr (Sum.inl q)))) = _
    rw [hF.2, hx, div_one]
  · have hx : frameSelfFactor S (Sum.inr (Sum.inr p)) = 1 := rfl
    show S.residueEval (TS.frameDeriv j (S.residueCoordLift (Sum.inr (Sum.inr p)))) = _
    rw [hF.2, hx, div_one]

theorem abarX_frameDeriv (hT : TS.IsTerminalSettingData) (j : Fin TS.ρ) (i : Fin S.numRoots) (a : Fin S.dim) (ha : (a : ℕ) = i) :
    Statement.derivParamLogResidue S (TS.frameDeriv j) a = TS.toCoordData.algebroid.boundaryCoeffApply (TS.frame.scaledFrameMatrix S.frame j) i := by
  have hS := hT.isStdG.toIsStandardRings
  have hai : (a : ℕ) < S.numRoots := by omega
  have hnB : boundaryParam S i = S.regularParams a := by
    unfold boundaryParam boundaryNat; rw [dif_pos (by omega)]; congr 1; exact Fin.ext ha.symm
  have hq : ∀ m, TS.derivBasis m (S.regularParams a) / S.regularParams a ∈ S.kummerNormalization := by
    intro m
    obtain ⟨g, hg, hge⟩ := (hT.derivBasis_mem m).2.2 a hai
    by_cases h0 : S.regularParams a = 0
    · rw [h0, div_zero]; exact S.kummerNormalization.zero_mem
    · rw [hge, mul_div_cancel_left₀ _ h0]; exact hg
  have hq' : ∀ m, TS.derivBasis m (S.regularParams a) / S.regularParams a ∈ S.strictHenselization := fun m => hS.kummerNormalization_le (hq m)
  have hterm : ∀ m, TS.frameLift j m * (TS.derivBasis m (S.regularParams a) / S.regularParams a) ∈ S.strictHenselization := fun m => S.strictHenselization.mul_mem (h_mem_Osh hT j m) (hq' m)
  have e : Statement.derivParamLogCoeff S (TS.frameDeriv j) a = S.liftedMonomial (TS.frame.frameExponent j) * ∑ m, TS.frameLift j m * (TS.derivBasis m (S.regularParams a) / S.regularParams a) := by
    simp only [Statement.derivParamLogCoeff, frameDeriv_apply, mul_div_assoc, Finset.sum_div]
  show S.residueEval (Statement.derivParamLogCoeff S (TS.frameDeriv j) a) = _
  rw [e, hS.residueEval_mul _ (X_gam_mem_Osh hT j) _ (S.strictHenselization.sum_mem fun m _ => hterm m), ev_finsetSum hS _ _ fun m _ => hterm m,
    ev_X_eq_xpow hT j, Finset.mul_sum]
  show _ = ∑ m, TS.frame.scaledFrameMatrix S.frame j m * TS.boundaryCoeff m i
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hS.residueEval_mul _ (h_mem_Osh hT j m) _ (hq' m), (hT.frameLift_ev j m).2.1, ← hnB, hT.boundaryCoeff_eq_ev m i]
  show _ = S.frame.valuePow (TS.frame.frameExponent j) * TS.frame.frameMatrix j m * TS.boundaryCoeff m i
  ring

end Term

end Foliation.AllRanks.Local.TerminalCase

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition SplittingOperator Local.Statement Splitting Statement Curves.LocalToGlobal StrictHenselianSetting GradedData RuleLists TowerCharts Foliation.Statement TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem frameExpansionOfTerminalDerivation : FrameDerivExpansion (k := k) (Ω := Ω) (E := E) := by
  intro S Ξ _ _ TS hT j
  classical
  have hS := hT.isStdG.toIsStandardRings
  have h1 := coefficientFieldLifts_of_toIsStandardRings hS
  have hnOsh : ∀ i, S.regularParams i ∈ S.strictHenselization := fun i => hS.kummerNormalization_le (hS.regularParams_mem i)
  obtain ⟨-, hexp, -, -⟩ := gradedFrameDerivationsExist S hT.isStdG
  obtain ⟨hfp, hai, -⟩ := frameCoefficients_mem_of_inHenselLogDerivations hS (frameDeriv_inHenselLogDerivations hT j)
  choose fpc hfpc1 hfpc2 using fun p => hexp _ (hfp p)
  have hai' : ∀ i : Fin S.dim, ∃ c : Fin S.dim → E, (∀ i', c i' ∈ S.strictHenselization) ∧
      ((i : ℕ) < S.numRoots → Statement.derivParamLogCoeff S (TS.frameDeriv j) i = S.residueEvalInv (S.residueEval (Statement.derivParamLogCoeff S (TS.frameDeriv j) i)) + ∑ i', S.regularParams i' * c i') := by
    intro i
    by_cases hi : (i : ℕ) < S.numRoots
    · obtain ⟨c, hc1, hc2⟩ := hexp _ (hai i hi); exact ⟨c, hc1, fun _ => hc2⟩
    · exact ⟨0, fun _ => S.strictHenselization.zero_mem, fun h => absurd h hi⟩
  choose aij haij1 haij2 using hai'
  have hcl' : ∀ l : Fin S.dim, ∃ c : Fin S.dim → E, (∀ i, c i ∈ S.strictHenselization) ∧ (S.numRoots ≤ (l : ℕ) →
      Statement.derivParam S (TS.frameDeriv j) l = ∑ i, S.regularParams i * c i ∧ ∀ (l₀ l' : Fin (S.dim - S.numRoots)) (i : Fin S.dim),
        (l : ℕ) = S.numRoots + l₀ → (i : ℕ) = S.numRoots + l' → S.residueEval (c i) = TS.toCoordData.module₂.connMatrixAt (TS.frame.scaledFrameMatrix S.frame j) l₀ l') := by
    intro l
    by_cases hl : S.numRoots ≤ (l : ℕ)
    · obtain ⟨c, hc, he, hev⟩ := derivParam_frameDeriv_expansion hT j l hl; exact ⟨c, hc, fun _ => ⟨he, hev⟩⟩
    · exact ⟨0, fun _ => S.strictHenselization.zero_mem, fun h => absurd h hl⟩
  choose cl hcl1 hcl2 using hcl'
  choose dd hdd1 hdd2 using fun l i => hexp _ (hcl1 l i)
  have hEl : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Statement.derivParamResidue S (TS.frameDeriv j) l = 0 := by
    intro l hl
    show S.residueEval (Statement.derivParam S (TS.frameDeriv j) l) = 0
    rw [(hcl2 l hl).1, ev_finsetSum hS _ _ fun i _ => S.strictHenselization.mul_mem (hnOsh i) (hcl1 l i)]
    exact Finset.sum_eq_zero fun i _ => by
      rw [hS.residueEval_mul _ (hnOsh i) _ (hcl1 l i), ev_n_eq_zero_of_isStdRg hS, zero_mul]
  refine ⟨fpc, aij, fun l i => S.residueEvalInv (S.residueEval (cl l i)),
    fun l i => cl l i + ∑ i' : Fin S.dim, (if S.numRoots ≤ (i' : ℕ) then S.regularParams i' * dd l i' i else 0),
    fun l i' i'' => dd l i' i'', ⟨fun p => hfpc2 p, fun i hi => haij2 i hi, fun l hl => ?_, fun p i => hfpc1 p i,
    fun i i' => haij1 i i', fun l i => ?_, fun l i' i'' => hdd1 l i' i'', fun l l' => ?_⟩, hEl, ?_, ?_, ?_⟩
  · have e : Statement.derivParam S (TS.frameDeriv j) l = S.residueEvalInv (Statement.derivParamResidue S (TS.frameDeriv j) l) + ∑ i, S.regularParams i * cl l i := by
      rw [hEl l hl, CodimOne.CurvesInputs.up_zero_of_coefficientFieldLifts_of_isStdRg h1 hS, zero_add]; exact (hcl2 l hl).1
    exact e.trans (add_sum_mul_regroup S.numRoots S.regularParams (cl l) (fun i => S.residueEvalInv (S.residueEval (cl l i))) (dd l) _
      (fun i _ => hdd2 l i))
  · refine S.strictHenselization.add_mem (hcl1 l i) (S.strictHenselization.sum_mem fun i' _ => ?_)
    split_ifs
    · exact S.strictHenselization.mul_mem (hnOsh i') (hdd1 l i' i)
    · exact S.strictHenselization.zero_mem
  · exact (CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts h1 (hS.residueEval_mem _ (hcl1 l l'))).1
  · intro l l' a b ha hb
    rw [CodimOne.CurvesInputs.ev_up_of_coefficientFieldLifts h1 (hS.residueEval_mem _ (hcl1 a b))]
    exact (hcl2 a (by omega)).2 l l' b ha hb
  · intro i a ha
    exact abarX_frameDeriv hT j i a ha
  · intro p
    exact ev_derivCoordCoeff_frameDeriv hT j p

end Foliation.AllRanks.Local.TerminalCase
