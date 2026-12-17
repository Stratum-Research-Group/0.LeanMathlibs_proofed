import Foliation.AllRanks.Local.Splitting.ConnectionLatticeStatements
import Foliation.AllRanks.Local.SplittingOperator.FrameDerivationCoefficients
import Foliation.Curves.Local.Derivations.ValueGroup
import Foliation.Curves.Local.ThickTowers.DifferentialForms
import Foliation.Curves.Local.NormalModule.ExponentArithmetic

universe u

namespace Foliation.AllRanks.Local.Splitting

open Curves.Local.Derivations Curves.Local.ThickTowers SplittingOperator Statement Matrix

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

structure IsValSeminorm (K : IntermediateField k Ω) {ρ : ℕ} (f : (Fin ρ → Ω) → EReal) : Prop where
  min_le_add : ∀ X Y, min (f X) (f Y) ≤ f (X + Y)
  smul_eq_addVal_add : ∀ (c : Ω) X, f (c • X) = addVal c + f X
  eq_top_or_mem_divisibleValueGroup : ∀ X, f X = ⊤ ∨ ∃ g ∈ divisibleValueGroup K, f X = ((g : ℝ) : EReal)

theorem isValSeminorm_nu_linear {K : IntermediateField k Ω} (hS : IsCompletedAlgClosureSetup K) {ρ : ℕ} (ℓ : (Fin ρ → Ω) → Ω)
    (hadd : ∀ X Y, ℓ (X + Y) = ℓ X + ℓ Y) (hsmul : ∀ (c : Ω) X, ℓ (c • X) = c * ℓ X) :
    IsValSeminorm K (fun X => addVal (ℓ X)) where
  min_le_add X Y := by simp only [hadd]; exact Curves.Local.NormalModule.min_nu_le_nu_add _ _
  smul_eq_addVal_add c X := by simp only [hsmul]; exact Curves.Local.NormalModule.nu_mul _ _
  eq_top_or_mem_divisibleValueGroup X := by
    by_cases h : ℓ X = 0
    · left; simp only [h]; exact Curves.Local.NormalModule.nu_zero
    · right; exact ⟨addValReal (ℓ X), addValReal_mem_divisibleValueGroup_of_isCompletedAlgClosureSetup hS h, nu_eq_addValReal h⟩

theorem isValSeminorm_min {K : IntermediateField k Ω} {ρ : ℕ} {f g : (Fin ρ → Ω) → EReal} (hf : IsValSeminorm K f) (hg : IsValSeminorm K g) :
    IsValSeminorm K (fun X => min (f X) (g X)) where
  min_le_add X Y := le_min (le_trans (min_le_min (min_le_left _ _) (min_le_left _ _)) (hf.min_le_add X Y))
    (le_trans (min_le_min (min_le_right _ _) (min_le_right _ _)) (hg.min_le_add X Y))
  smul_eq_addVal_add c X := by
    simp only [hf.smul_eq_addVal_add, hg.smul_eq_addVal_add]
    exact (Monotone.map_min (fun a b h => add_le_add (le_refl (addVal c)) h)).symm
  eq_top_or_mem_divisibleValueGroup X := by
    rcases min_choice (f X) (g X) with h | h <;> simp only [h]
    · exact hf.eq_top_or_mem_divisibleValueGroup X
    · exact hg.eq_top_or_mem_divisibleValueGroup X

theorem isValSeminorm_iInf {K : IntermediateField k Ω} {ρ : ℕ} {ι : Type} [Fintype ι] (f : ι → (Fin ρ → Ω) → EReal)
    (hf : ∀ i, IsValSeminorm K (f i)) : IsValSeminorm K (fun X => ⨅ i, f i X) where
  min_le_add X Y := le_iInf fun i => le_trans (min_le_min (iInf_le _ i) (iInf_le _ i)) ((hf i).min_le_add X Y)
  smul_eq_addVal_add c X := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp only [iInf_of_empty]; exact (EReal.add_top_of_ne_bot (Curves.Local.NormalModule.nu_ne_bot c)).symm
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min (fun i => f i X)
    have e1 : ⨅ i, f i X = f i₀ X := le_antisymm (iInf_le _ _) (le_iInf hi₀)
    have e2 : ⨅ i, f i (c • X) = f i₀ (c • X) := le_antisymm (iInf_le _ _) (le_iInf fun i => by
      rw [(hf i).smul_eq_addVal_add, (hf i₀).smul_eq_addVal_add]; exact add_le_add (le_refl (addVal c)) (hi₀ i))
    rw [e1, e2, (hf i₀).smul_eq_addVal_add]
  eq_top_or_mem_divisibleValueGroup X := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · left; simp only [iInf_of_empty]
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min (fun i => f i X)
    have e1 : ⨅ i, f i X = f i₀ X := le_antisymm (iInf_le _ _) (le_iInf hi₀)
    rw [e1]; exact (hf i₀).eq_top_or_mem_divisibleValueGroup X

theorem anchor_apply_eq_sum (A : AlgebroidData k Ω) (X : Fin A.ρ → Ω) (h : Ω) : A.anchor X h = ∑ j, X j * A.basisAnchor j h := by
  show (Derivation.coeFnAddMonoidHom (∑ j, X j • A.basisAnchor j)) h = _
  rw [map_sum, Finset.sum_apply]; rfl

theorem anchorOrderOnBase_eq_min_iInf {K : IntermediateField k Ω} {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) (A : AlgebroidData k Ω) (X : Fin A.ρ → Ω) :
    A.anchorOrderOnBase F X = min (⨅ l, addVal (A.anchor X (F.valueCoord l) / F.valueCoord l)) (⨅ j, addVal (A.anchor X (F.residueCoord j))) :=
  (derivationFrameExpansion_any K F hStd (A.anchor X)).1

theorem isValSeminorm_nu_sum {K : IntermediateField k Ω} (hS : IsCompletedAlgClosureSetup K) {ρ : ℕ} (g : Fin ρ → Ω) :
    IsValSeminorm K (fun X : Fin ρ → Ω => addVal (∑ j, X j * g j)) :=
  isValSeminorm_nu_linear hS _ (by intro X Y; simp [_root_.add_mul, Finset.sum_add_distrib])
    (by intro c X; simp [Finset.mul_sum, _root_.mul_assoc])

theorem tauSeminorm_eq_min {K : IntermediateField k Ω} {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) {A : AlgebroidData k Ω} {N₁ N₂ : AlgebroidModule A}
    (T₁ : TurrittinDecomp N₁) (T₂ : TurrittinDecomp N₂) (X : Fin A.ρ → Ω) :
    tauSeminorm F T₁ T₂ X = min (min (min (⨅ l, addVal (∑ j, X j * (A.basisAnchor j (F.valueCoord l) / F.valueCoord l)))
      (⨅ l, addVal (∑ j, X j * A.basisAnchor j (F.residueCoord l)))) (⨅ i, addVal (∑ j, X j * A.boundaryCoeff j i)))
      (min (⨅ a, addVal (∑ j, X j * T₁.twistForm a j)) (⨅ a, addVal (∑ j, X j * T₂.twistForm a j))) := by
  simp only [tauSeminorm, AlgebroidData.horizontalOrder, anchorOrderOnBase_eq_min_iInf hStd, TurrittinDecomp.minTwistFormVal, TurrittinDecomp.twistFormApply, AlgebroidData.boundaryCoeffApply, anchor_apply_eq_sum, Finset.sum_div,
    mul_div_assoc]

theorem isValSeminorm_tauSeminorm {K : IntermediateField k Ω} {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) {A : AlgebroidData k Ω} {N₁ N₂ : AlgebroidModule A}
    (T₁ : TurrittinDecomp N₁) (T₂ : TurrittinDecomp N₂) : IsValSeminorm K (tauSeminorm F T₁ T₂) := by
  have hS : IsCompletedAlgClosureSetup K := hStd.1.2.2
  have e : tauSeminorm F T₁ T₂ = fun X => min (min (min (⨅ l, addVal (∑ j, X j * (A.basisAnchor j (F.valueCoord l) / F.valueCoord l)))
      (⨅ l, addVal (∑ j, X j * A.basisAnchor j (F.residueCoord l)))) (⨅ i, addVal (∑ j, X j * A.boundaryCoeff j i)))
      (min (⨅ a, addVal (∑ j, X j * T₁.twistForm a j)) (⨅ a, addVal (∑ j, X j * T₂.twistForm a j))) :=
    funext fun X => tauSeminorm_eq_min hStd T₁ T₂ X
  rw [e]
  exact isValSeminorm_min (isValSeminorm_min (isValSeminorm_min
    (isValSeminorm_iInf (fun l X => addVal (∑ j, X j * (A.basisAnchor j (F.valueCoord l) / F.valueCoord l))) fun l => isValSeminorm_nu_sum hS _)
    (isValSeminorm_iInf (fun l X => addVal (∑ j, X j * A.basisAnchor j (F.residueCoord l))) fun l => isValSeminorm_nu_sum hS _))
    (isValSeminorm_iInf (fun i X => addVal (∑ j, X j * A.boundaryCoeff j i)) fun i => isValSeminorm_nu_sum hS _))
    (isValSeminorm_min (isValSeminorm_iInf (fun a X => addVal (∑ j, X j * T₁.twistForm a j)) fun a => isValSeminorm_nu_sum hS _)
      (isValSeminorm_iInf (fun a X => addVal (∑ j, X j * T₂.twistForm a j)) fun a => isValSeminorm_nu_sum hS _))

theorem tauSeminorm_properties (K : IntermediateField k Ω) (F : MonomialFrame K) : TauUltrametricSeminorm K F := by
  intro hStd A N₁ N₂ T₁ T₂ _
  have hG := isValSeminorm_tauSeminorm hStd T₁ T₂
  exact ⟨hG.min_le_add, hG.smul_eq_addVal_add, hG.eq_top_or_mem_divisibleValueGroup⟩

theorem minEigenvalueVal_mem_divisibleValueGroup {K : IntermediateField k Ω} (hS : IsCompletedAlgClosureSetup K) {q : ℕ} {B : Matrix (Fin q) (Fin q) Ω}
    (hB : ¬ IsNilpotent B) : ∃ s : ℝ, s ∈ divisibleValueGroup K ∧ minEigenvalueVal B = ((s : ℝ) : EReal) := by
  have : IsAlgClosed Ω := hS.isAlgClosed
  classical
  have hmon := Matrix.charpoly_monic B
  have hne : B.charpoly ≠ 0 := hmon.ne_zero
  have hex : ∃ μ ∈ B.charpoly.roots.toFinset, μ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hB
    have hcard := IsAlgClosed.card_roots_eq_natDegree (p := B.charpoly)
    have heq := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hcard
    have hroots : B.charpoly.roots = Multiset.replicate (Multiset.card B.charpoly.roots) 0 :=
      Multiset.eq_replicate.2 ⟨rfl, fun μ hμ => hcon μ (Multiset.mem_toFinset.2 hμ)⟩
    refine ⟨Multiset.card B.charpoly.roots, ?_⟩
    have hCH := Matrix.aeval_self_charpoly B
    rw [← heq, hroots] at hCH
    simpa [Multiset.map_replicate, Multiset.prod_replicate] using hCH
  obtain ⟨μ₁, hμ₁, hμ₁0⟩ := hex
  obtain ⟨μ₀, hμ₀, hmin⟩ := Finset.exists_min_image B.charpoly.roots.toFinset (fun μ => addVal μ) ⟨μ₁, hμ₁⟩
  have hroot : ∀ μ, B.charpoly.IsRoot μ ↔ μ ∈ B.charpoly.roots.toFinset := fun μ => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
  have h0 : μ₀ ≠ 0 := by
    intro h
    have := hmin μ₁ hμ₁
    rw [h, Curves.Local.NormalModule.nu_zero, top_le_iff, Curves.Local.ThickTowers.nu_eq_top_iff'] at this
    exact hμ₁0 this
  refine ⟨addValReal μ₀, addValReal_mem_divisibleValueGroup_of_isCompletedAlgClosureSetup hS h0, ?_⟩
  rw [← nu_eq_addValReal h0]
  apply le_antisymm
  · exact iInf₂_le μ₀ ((hroot μ₀).2 hμ₀)
  · exact le_iInf₂ fun μ hμ => hmin μ ((hroot μ).1 hμ)

theorem turrittinDecomp_piece_connMatrixAt {A : AlgebroidData k Ω} {M : AlgebroidModule A} (T : TurrittinDecomp M) (a : Fin T.numPieces) (X : Fin A.ρ → Ω) :
    (T.piece a).connMatrixAt X = (∑ j, X j • T.pieceMatrix a j) - T.twistFormApply a X • (1 : Matrix (Fin (T.pieceDim a)) (Fin (T.pieceDim a)) Ω) := by
  show ∑ j, X j • (T.pieceMatrix a j - T.twistForm a j • (1 : Matrix (Fin (T.pieceDim a)) (Fin (T.pieceDim a)) Ω)) =
    (∑ j, X j • T.pieceMatrix a j) - (∑ j, X j * T.twistForm a j) • (1 : Matrix (Fin (T.pieceDim a)) (Fin (T.pieceDim a)) Ω)
  simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, smul_smul]

theorem turrittinDecomp_nabla_pieceBasis_sum {A : AlgebroidData k Ω} {M : AlgebroidModule A} (T : TurrittinDecomp M) (hsub : ∀ a j, entrywiseDeriv (A.basisAnchor j) (T.pieceBasis a) + T.pieceBasis a * M.connMatrix j =
      T.pieceMatrix a j * T.pieceBasis a) (a : Fin T.numPieces) (X : Fin A.ρ → Ω) :
    entrywiseDeriv (A.anchor X) (T.pieceBasis a) + T.pieceBasis a * M.connMatrixAt X = (∑ j, X j • T.pieceMatrix a j) * T.pieceBasis a := by
  have h1 : entrywiseDeriv (A.anchor X) (T.pieceBasis a) = ∑ j, X j • entrywiseDeriv (A.basisAnchor j) (T.pieceBasis a) := by
    ext i l; simp [entrywiseDeriv, anchor_apply_eq_sum, Matrix.sum_apply]
  rw [h1, AlgebroidModule.connMatrixAt, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, ← smul_add, hsub a j, Matrix.smul_mul]

theorem turrittinDecomp_eq_zero_of_span {A : AlgebroidData k Ω} {M : AlgebroidModule A} (T : TurrittinDecomp M)
    (hspan : Submodule.span Ω (Set.range (fun p : (Σ a : Fin T.numPieces, Fin (T.pieceDim a)) => T.pieceBasis p.1 p.2)) = ⊤)
    (N : Matrix (Fin M.rank) (Fin M.rank) Ω) (h : ∀ a, T.pieceBasis a * N = 0) : N = 0 := by
  have hle : Submodule.span Ω (Set.range (fun p : (Σ a : Fin T.numPieces, Fin (T.pieceDim a)) => T.pieceBasis p.1 p.2)) ≤
      LinearMap.ker (Matrix.vecMulLinear N) := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨a, i⟩, rfl⟩
    have e : T.pieceBasis a i ᵥ* N = (T.pieceBasis a * N) i := by ext j; simp [Matrix.vecMul, Matrix.mul_apply, dotProduct]
    show T.pieceBasis a i ᵥ* N = 0
    rw [e, h a]; rfl
  rw [hspan] at hle
  ext i j
  have := hle (Submodule.mem_top (x := Pi.single i 1))
  have := congrFun this j
  simpa [Matrix.vecMulLinear, Matrix.single_one_vecMul] using this

theorem anchor_ne_zero_of_tauSeminorm_eq_top (K : IntermediateField k Ω) (F : MonomialFrame K) : AnchorNeZeroOfTauInfinite K F := by
  intro hStd A N₁ N₂ T₁ T₂ _ _ _ hNo _ hT2 X hX htau
  have hS : IsCompletedAlgClosureSetup K := hStd.1.2.2
  have htau' := htau
  simp only [tauSeminorm, AlgebroidData.horizontalOrder, min_eq_top, iInf_eq_top, TurrittinDecomp.minTwistFormVal] at htau'
  obtain ⟨⟨_, hab⟩, _, h2⟩ := htau'
  have hhat : A.anchor X ≠ 0 := by
    intro hz
    have hiso : A.MemIsotropy X := ⟨hz, fun i => Curves.Local.ThickTowers.nu_eq_top_iff'.1 (hab i)⟩
    have hnn : ¬ IsNilpotent (N₂.connMatrixAt X) := fun hn => hX (hNo X hiso hn)
    have hbeta : ∀ a, T₂.twistFormApply a X = 0 := fun a => Curves.Local.ThickTowers.nu_eq_top_iff'.1 (h2 a)
    obtain ⟨a, ha⟩ : ∃ a, ¬ IsNilpotent ((T₂.piece a).connMatrixAt X) := by
      by_contra hcon
      push Not at hcon
      apply hnn
      have hn : ∀ a, ∃ n : ℕ, (∑ j, X j • T₂.pieceMatrix a j) ^ n = 0 := fun a => by
        have := hcon a
        rw [turrittinDecomp_piece_connMatrixAt, hbeta a, zero_smul, sub_zero] at this
        exact this
      choose n hn using hn
      refine ⟨∑ a, n a, ?_⟩
      apply turrittinDecomp_eq_zero_of_span T₂ hT2.span_eq_top
      intro a
      have hs := turrittinDecomp_nabla_pieceBasis_sum T₂ hT2.nabla_pieceBasis a X
      rw [hz] at hs
      have hs' : T₂.pieceBasis a * N₂.connMatrixAt X = (∑ j, X j • T₂.pieceMatrix a j) * T₂.pieceBasis a := by
        have h0 : entrywiseDeriv (0 : Derivation k Ω Ω) (T₂.pieceBasis a) = 0 := by ext i l; simp [entrywiseDeriv]
        rw [h0, zero_add] at hs; exact hs
      have hpow : ∀ m : ℕ, T₂.pieceBasis a * N₂.connMatrixAt X ^ m = (∑ j, X j • T₂.pieceMatrix a j) ^ m * T₂.pieceBasis a := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hs', ← Matrix.mul_assoc, ← pow_succ]
      rw [hpow, pow_eq_zero_of_le (Finset.single_le_sum (fun b _ => Nat.zero_le (n b)) (Finset.mem_univ a)) (hn a),
        Matrix.zero_mul]
    obtain ⟨s, hs, hsE⟩ := minEigenvalueVal_mem_divisibleValueGroup hS ha
    refine hT2.piece_not_sees a X s ⟨hX, ⟨?_, hs, Or.inl ?_⟩, Or.inr ⟨hz, hsE⟩⟩
    · rw [hz]; exact Submodule.zero_mem _
    · rw [hz, phi_zero]; exact EReal.coe_lt_top s
  refine ⟨hhat, ?_⟩
  rw [htau]
  obtain ⟨h, hh⟩ : ∃ h, A.anchor X h ≠ 0 := by
    by_contra H; push Not at H; exact hhat (Derivation.ext H)
  have hh0 : h ≠ 0 := by rintro rfl; simp at hh
  calc A.anchorOrder X ≤ addVal (A.anchor X h) - addVal h := iInf₂_le h hh0
    _ < ⊤ := by
      rw [nu_eq_addValReal hh, nu_eq_addValReal hh0, ← EReal.coe_sub]; exact EReal.coe_lt_top _

theorem tauSeminorm_lt_top_of_terminal (K : IntermediateField k Ω) (F : MonomialFrame K) : TauFiniteInTerminalCase K F := by
  intro hStd A N₁ N₂ T₁ T₂ hA hF1 hF2 hNo hT1 hT2 hterm X hX
  rw [lt_top_iff_ne_top]
  intro htop
  have h := (anchor_ne_zero_of_tauSeminorm_eq_top K F hStd A N₁ N₂ T₁ T₂ hA hF1 hF2 hNo hT1 hT2 X hX htop).2
  exact absurd (hterm X hX) (not_le.2 h)

theorem nablaVec_row_eq (D : Derivation k Ω Ω) {q : ℕ} (B P : Matrix (Fin q) (Fin q) Ω) (i : Fin q) :
    nablaVec D B (P i) = (entrywiseDeriv D P + P * B) i := by
  ext j; simp [nablaVec, entrywiseDeriv, Matrix.vecMul, Matrix.mul_apply, dotProduct]

theorem gauge_eq_of_rows (D : Derivation k Ω Ω) {q : ℕ} (B P G : Matrix (Fin q) (Fin q) Ω) (hP : IsUnit P.det)
    (h : ∀ i, nablaVec D B (P i) = G i ᵥ* P) : Statement.gaugeTransform D B P = G := by
  have e : entrywiseDeriv D P + P * B = G * P := by
    ext i j
    have := congrFun (h i) j
    rw [nablaVec_row_eq] at this
    rw [this]; simp [Matrix.vecMul, Matrix.mul_apply, dotProduct]
  rw [Statement.gaugeTransform, e, Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP, Matrix.mul_one]

theorem gauge_mul_eq_entrywiseDeriv_add (D : Derivation k Ω Ω) {q : ℕ} (B P : Matrix (Fin q) (Fin q) Ω) (hP : IsUnit P.det) :
    Statement.gaugeTransform D B P * P = entrywiseDeriv D P + P * B := by
  rw [Statement.gaugeTransform, Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP, Matrix.mul_one]

theorem nu_map_isometry (sc : Ω ≃ₐ[k] Ω) (hiso : ∀ a : Ω, ‖sc a‖ = ‖a‖) (a : Ω) : addVal (sc a) = addVal a := by
  by_cases h : a = 0
  · simp [h]
  · have h' : sc a ≠ 0 := by simpa using h
    rw [nu_eq_addValReal h, nu_eq_addValReal h', addValReal, addValReal, hiso]

theorem gauge_transport_semilinear (sc : Ω ≃ₐ[k] Ω) (D D' : Derivation k Ω Ω) {q : ℕ} (B B' V P : Matrix (Fin q) (Fin q) Ω)
    (hrel : ∀ w, nablaVec D' B' ((fun j => sc (w j)) ᵥ* V) = (fun j => sc (nablaVec D B w j)) ᵥ* V)
    (hP : IsUnit P.det) (hV : IsUnit V.det) :
    IsUnit (P.map sc * V).det ∧ Statement.gaugeTransform D' B' (P.map sc * V) = (Statement.gaugeTransform D B P).map sc := by
  have hdet : IsUnit (P.map sc * V).det := by
    rw [Matrix.det_mul]
    refine IsUnit.mul ?_ hV
    have : (P.map sc).det = sc P.det := (RingHom.map_det (sc : Ω →+* Ω) P).symm
    rw [this]; exact hP.map sc
  refine ⟨hdet, gauge_eq_of_rows D' B' _ _ hdet fun i => ?_⟩
  have hrow : (P.map sc * V) i = (fun j => sc (P i j)) ᵥ* V := by
    ext j; simp [Matrix.vecMul, Matrix.mul_apply, dotProduct]
  rw [hrow, hrel, nablaVec_row_eq, ← gauge_mul_eq_entrywiseDeriv_add D B P hP]
  ext j
  simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.map_apply, map_sum, _root_.map_mul]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

theorem entriesValueGt_map_isometry (sc : Ω ≃ₐ[k] Ω) (hiso : ∀ a : Ω, ‖sc a‖ = ‖a‖) {q : ℕ} (G : Matrix (Fin q) (Fin q) Ω) (c : EReal) :
    EntriesValueGt (G.map sc) c ↔ EntriesValueGt G c := by
  simp only [EntriesValueGt, Matrix.map_apply, nu_map_isometry sc hiso]

theorem exists_gauge_entriesValueGt_transport (sc : Ω ≃ₐ[k] Ω) (hiso : ∀ a : Ω, ‖sc a‖ = ‖a‖) (D D' : Derivation k Ω Ω) {q : ℕ}
    (B B' V : Matrix (Fin q) (Fin q) Ω) (hV : IsUnit V.det)
    (hrel : ∀ w, nablaVec D' B' ((fun j => sc (w j)) ᵥ* V) = (fun j => sc (nablaVec D B w j)) ᵥ* V) (c : EReal) :
    (∃ P : Matrix (Fin q) (Fin q) Ω, IsUnit P.det ∧ EntriesValueGt (Statement.gaugeTransform D B P) c) ↔
      (∃ P : Matrix (Fin q) (Fin q) Ω, IsUnit P.det ∧ EntriesValueGt (Statement.gaugeTransform D' B' P) c) := by
  constructor
  · rintro ⟨P, hP, hG⟩
    obtain ⟨h1, h2⟩ := gauge_transport_semilinear sc D D' B B' V P hrel hP hV
    exact ⟨_, h1, by rw [h2, entriesValueGt_map_isometry sc hiso]; exact hG⟩
  · rintro ⟨P', hP', hG⟩
    set P : Matrix (Fin q) (Fin q) Ω := (P' * V⁻¹).map sc.symm
    have hPm : P.map sc * V = P' := by
      have : P.map sc = P' * V⁻¹ := by
        ext i j; simp only [P, Matrix.map_apply, AlgEquiv.apply_symm_apply]
      rw [this, Matrix.mul_assoc, Matrix.nonsing_inv_mul V hV, Matrix.mul_one]
    have hP : IsUnit P.det := by
      rw [isUnit_iff_ne_zero]
      intro h0
      have : (P.map sc * V).det = 0 := by
        have e : (P.map sc).det = sc P.det := (RingHom.map_det (sc : Ω →+* Ω) P).symm
        rw [Matrix.det_mul, e, h0, _root_.map_zero, MulZeroClass.zero_mul]
      rw [hPm] at this
      exact (isUnit_iff_ne_zero.1 hP') this
    obtain ⟨_, h2⟩ := gauge_transport_semilinear sc D D' B B' V P hrel hP hV
    rw [hPm] at h2
    exact ⟨P, hP, by rw [← entriesValueGt_map_isometry sc hiso, ← h2]; exact hG⟩

theorem bothConnMatricesAboveAnchorOrder_iff_symmetry_act (K : IntermediateField k Ω) (F : MonomialFrame K) : StarConditionSymmetric K F := by
  intro _ A N₁ N₂ S _ hS X
  unfold BothConnMatricesAboveAnchorOrder HasConnMatrixAboveAnchorOrder
  rw [hS.anchorOrder_act X, hS.horizontalOrder_act X,
    exists_gauge_entriesValueGt_transport S.fieldAut hS.fieldAut_isometry (A.anchor X) (A.anchor (S.actAlgebroid X)) (N₁.connMatrixAt X) (N₁.connMatrixAt (S.actAlgebroid X)) S.moduleMatrix₁ hS.moduleMatrix₁_unit
      (fun w => hS.nabla_actModule₁ X w) (A.anchorOrder X),
    exists_gauge_entriesValueGt_transport S.fieldAut hS.fieldAut_isometry (A.anchor X) (A.anchor (S.actAlgebroid X)) (N₂.connMatrixAt X) (N₂.connMatrixAt (S.actAlgebroid X)) S.moduleMatrix₂ hS.moduleMatrix₂_unit
      (fun w => hS.nabla_actModule₂ X w) (A.anchorOrder X)]

end Foliation.AllRanks.Local.Splitting
