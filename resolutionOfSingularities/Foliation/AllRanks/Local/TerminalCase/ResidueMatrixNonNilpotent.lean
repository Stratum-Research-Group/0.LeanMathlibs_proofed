import Foliation.AllRanks.Local.TerminalCase.LevelGaloisInvariance
import Foliation.AllRanks.Local.TerminalCase.SimplicityReduction
import Foliation.AllRanks.Local.Splitting.StarConditionCriterion

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers GoodLocus Splitting Statement Matrix
open Curves.Local.NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem norm_lt_one_iff_nu (a : Ω) : ‖a‖ < 1 ↔ (0 : EReal) < addVal a := by
  have := lt_nu_iff a 0
  simp only [EReal.coe_zero, neg_zero, Real.exp_zero] at this
  exact this.symm

theorem norm_le_one_iff_nu (a : Ω) : ‖a‖ ≤ 1 ↔ (0 : EReal) ≤ addVal a := by
  have := le_nu_iff a 0
  simp only [EReal.coe_zero, neg_zero, Real.exp_zero] at this
  exact this.symm

theorem norm_eq_one_of_nu {a : Ω} (h : addVal a = 0) : ‖a‖ = 1 := by
  have h1 : ‖a‖ ≤ 1 := (norm_le_one_iff_nu a).2 h.ge
  have h2 : ¬ ‖a‖ < 1 := by rw [norm_lt_one_iff_nu, h]; exact lt_irrefl _
  linarith [not_lt.1 h2]

theorem norm_add_eq_of_lt {a b : Ω} (ha : ‖a‖ = 1) (hb : ‖b‖ < 1) : ‖a + b‖ = 1 := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [ha]; exact (ne_of_gt hb)), ha]
  exact max_eq_left hb.le

section Resid

variable (hk1 : ∀ c ∈ residueCoordAlgClosure F, c ≠ 0 → ‖c‖ = 1)
variable (hk2 : ∀ a : Ω, ‖a‖ ≤ 1 → ∃ c ∈ residueCoordAlgClosure F, ‖a - c‖ < 1)
include hk1 hk2

theorem norm_sum_le_one {ι : Type*} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _)
      (max_le (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem residueInKappa_sum {ι : Type*} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    residueInKappa F (∑ i ∈ s, f i) = ∑ i ∈ s, residueInKappa F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using residueInKappa_of_mem hk1 (zero_mem (residueCoordAlgClosure F))
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, ‖f i‖ ≤ 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      residueInKappa_add hk1 hk2 (hf a (Finset.mem_insert_self a s)) (norm_sum_le_one hk1 hk2 s f hs), ih hs]

theorem isIntegralMatrix_mul'' {m n p : Type} [Fintype n] {M : Matrix m n Ω} {N : Matrix n p Ω} (hM : Statement.IsIntegralMatrix M) (hN : Statement.IsIntegralMatrix N) :
    Statement.IsIntegralMatrix (M * N) := fun i j => by
  rw [Matrix.mul_apply]
  refine norm_sum_le_one hk1 hk2 _ _ fun l _ => ?_
  rw [norm_mul]; exact mul_le_one₀ (hM i l) (norm_nonneg _) (hN l j)

theorem residueInKappa_map_mul {m n p : Type} [Fintype n] {M : Matrix m n Ω} {N : Matrix n p Ω} (hM : Statement.IsIntegralMatrix M)
    (hN : Statement.IsIntegralMatrix N) : (M * N).map (residueInKappa F) = M.map (residueInKappa F) * N.map (residueInKappa F) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [residueInKappa_sum hk1 hk2 _ _ fun l _ => by rw [norm_mul]; exact mul_le_one₀ (hM i l) (norm_nonneg _) (hN l j)]
  exact Finset.sum_congr rfl fun l _ => residueInKappa_mul hk1 hk2 (hM i l) (hN l j)

theorem residueInKappa_map_add {m n : Type} {M N : Matrix m n Ω} (hM : Statement.IsIntegralMatrix M) (hN : Statement.IsIntegralMatrix N) :
    (M + N).map (residueInKappa F) = M.map (residueInKappa F) + N.map (residueInKappa F) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply]
  exact residueInKappa_add hk1 hk2 (hM i j) (hN i j)

theorem residueInKappa_map_trace {d : ℕ} {M : Matrix (Fin d) (Fin d) Ω} (hM : Statement.IsIntegralMatrix M) :
    (M.map (residueInKappa F)).trace = residueInKappa F M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.map_apply]
  exact (residueInKappa_sum hk1 hk2 _ _ fun i _ => hM i i).symm

end Resid

theorem not_isNilpotent_residue_gauge (hStd : IsStandardFramedSetup K F) (hk1 : ∀ c ∈ residueCoordAlgClosure F, c ≠ 0 → ‖c‖ = 1)
    (hk2 : ∀ a : Ω, ‖a‖ ≤ 1 → ∃ c ∈ residueCoordAlgClosure F, ‖a - c‖ < 1) {A : AlgebroidData k Ω} {M : AlgebroidModule A} (T : TurrittinDecomp M)
    (hT : T.IsTurrittin F) (X : Fin A.ρ → Ω) (P : Matrix (Fin M.rank) (Fin M.rank) Ω) (hP : IsUnit P.det)
    (hint : Statement.IsIntegralMatrix (Statement.gaugeTransform (A.anchor X) (M.connMatrixAt X) P)) (hstrict : ∀ h : Ω, h ≠ 0 → addVal h < addVal (A.anchor X h))
    (a : Fin T.numPieces) (hβ : addVal (T.twistFormApply a X) = 0) :
    ¬ IsNilpotent ((Statement.gaugeTransform (A.anchor X) (M.connMatrixAt X) P).map (residueInKappa F)) := by
  classical
  set D := A.anchor X with hDdef
  set B := M.connMatrixAt X with hBdef
  set H := Statement.gaugeTransform D B P with hHdef
  set W : Submodule Ω (Fin M.rank → Ω) := Submodule.span Ω (Set.range (T.pieceBasis a)) with hW
  have hE : LinearIndependent Ω (T.pieceBasis a) := hT.linearIndependent.comp (Sigma.mk a) sigma_mk_injective
  have hrank : Module.finrank Ω W = T.pieceDim a := by rw [finrank_span_eq_card hE]; simp
  obtain ⟨Eb, hEb, -, hsat⟩ := latticeInterSubspace_basis Ω ‹IsUltrametricDist Ω› M.rank P hP W
  set A' := ∑ j, X j • T.pieceMatrix a j with hA'def
  have hA' : Statement.entrywiseDeriv D (T.pieceBasis a) + T.pieceBasis a * B = A' * T.pieceBasis a := turrittinDecomp_nabla_pieceBasis_sum T hT.nabla_pieceBasis a X

  have hex : ∀ j, ∃ c : Fin (T.pieceDim a) → Ω, ∑ i, c i • T.pieceBasis a i = Eb j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun Ω).1 (hEb.1 j)
  choose Tm0 hTm0 using hex

  let e : Fin (Module.finrank Ω W) ≃ Fin (T.pieceDim a) := finCongr hrank
  set Tm : Matrix (Fin (Module.finrank Ω W)) (Fin (Module.finrank Ω W)) Ω := fun j i => Tm0 j (e i) with hTmdef
  set E' : Matrix (Fin (Module.finrank Ω W)) (Fin M.rank) Ω := fun i => T.pieceBasis a (e i) with hE'def
  have hE'li : LinearIndependent Ω E' := hE.comp e e.injective
  have hTE : Eb = Tm * E' := by
    funext j; rw [mul_apply_row_eq_vecMul, Matrix.vecMul_eq_sum, ← hTm0 j]
    rw [← Equiv.sum_comp e (fun i => Tm0 j i • T.pieceBasis a i)]
  have hinjT : Function.Injective fun v : Fin (Module.finrank Ω W) → Ω => v ᵥ* Tm := by
    intro v w hvw
    simp only at hvw
    apply vecMul_injective_of_linearIndependent' hEb.2.1
    rw [hTE, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hvw]
  have hTu : IsUnit Tm.det := (Matrix.isUnit_iff_isUnit_det Tm).1 (Matrix.vecMul_injective_iff_isUnit.1 hinjT)

  set A'' : Matrix (Fin (Module.finrank Ω W)) (Fin (Module.finrank Ω W)) Ω := fun i j => A' (e i) (e j) with hA''def
  have hA''E : Statement.entrywiseDeriv D E' + E' * B = A'' * E' := by
    funext i l
    have := congrFun (congrFun hA' (e i)) l
    simp only [Matrix.add_apply, Matrix.mul_apply, Statement.entrywiseDeriv] at this ⊢
    rw [this]
    exact (Equiv.sum_comp e (fun j => A' (e i) j * T.pieceBasis a j l)).symm
  have htrA'' : A''.trace = A'.trace := by
    simp only [Matrix.trace, Matrix.diag, hA''def]
    exact Equiv.sum_comp e (fun i => A' i i)
  set Ab := (Statement.entrywiseDeriv D Tm + Tm * A'') * Tm⁻¹ with hAb
  have hAbE : Statement.entrywiseDeriv D Eb + Eb * B = Ab * Eb := by
    rw [hTE, entrywiseDeriv_mul_leibniz, hAb, Matrix.mul_assoc _ Tm⁻¹, ← Matrix.mul_assoc Tm⁻¹,
      Matrix.nonsing_inv_mul Tm hTu, Matrix.one_mul, Matrix.add_mul, Matrix.mul_assoc Tm A'', ← hA''E,
      Matrix.mul_add, Matrix.mul_assoc Tm E' B]
    abel
  have hD0 : ∀ h : Ω, h ≠ 0 → addVal h + ((0 : ℝ) : EReal) ≤ addVal (D h) := fun h h0 => by
    rw [EReal.coe_zero, add_zero]; exact (hstrict h h0).le
  have hG0 : EntriesValueGe H ((0 : ℝ) : EReal) := fun i j => by
    rw [EReal.coe_zero]; exact (norm_le_one_iff_nu _).1 (hint i j)
  have hAbG : EntriesValueGe Ab ((0 : ℝ) : EReal) :=
    (connMatrixValueGeOfLattice k Ω ‹IsUltrametricDist Ω› D 0 hD0 M.rank B P hP hG0).2 W (Module.finrank Ω W) Eb Ab hEb hAbE
  have hAbI : Statement.IsIntegralMatrix Ab := fun i j => (norm_le_one_iff_nu _).2 (by simpa using hAbG i j)
  have htr := traceChangeOfBasis k Ω D M.rank (Module.finrank Ω W) B E' Eb A'' Ab Tm hE'li hTu hTE hA''E hAbE

  have hdet : Tm.det ≠ 0 := hTu.ne_zero
  have htrA : ‖A'.trace‖ = 1 := by
    apply norm_eq_one_of_nu
    rw [turrittinDecomp_trace_sum_pieceMatrix T hT.trace_pieceMatrix a X, nu_mul, nu_natCast_eq_zero hStd (hT.pieceDim_pos a), zero_add, hβ]
  have hsmall : ‖D Tm.det / Tm.det‖ < 1 := by
    rw [norm_lt_one_iff_nu]
    have := lt_nu_derivation_div (φ := 0) hdet (by rw [EReal.coe_zero, zero_add]; exact hstrict _ hdet)
    simpa using this
  have htrAb : ‖Ab.trace‖ = 1 := by rw [htr, htrA'', norm_add_eq_of_lt htrA hsmall]
  have hres0 : residueInKappa F Ab.trace ≠ 0 := by
    rw [Ne, residueInKappa_eq_zero_iff hk1 hk2 htrAb.le, htrAb]; exact lt_irrefl _

  set G := Eb * P⁻¹ with hGdef
  have hGI : Statement.IsIntegralMatrix G := fun i j => by
    show ‖(Eb * P⁻¹) i j‖ ≤ 1
    rw [mul_apply_row_eq_vecMul]
    exact hEb.2.2.1 i j
  have hGP : G * P = Eb := by rw [hGdef, Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP, Matrix.mul_one]
  have hrel : Statement.entrywiseDeriv D G + G * H = Ab * G := by
    have h1 : (Statement.entrywiseDeriv D G + G * H) * P = (Ab * G) * P := by
      rw [Matrix.add_mul, Matrix.mul_assoc G H P, hHdef, gauge_mul_eq_entrywiseDeriv_add_mul D B P hP, Matrix.mul_add,
        ← add_assoc, ← entrywiseDeriv_mul_leibniz, hGP, Matrix.mul_assoc Ab, hGP, ← Matrix.mul_assoc, hGP]
      exact hAbE
    have := congrArg (· * P⁻¹) h1
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP, Matrix.mul_one] at this
    exact this
  have hdG : (Statement.entrywiseDeriv D G).map (residueInKappa F) = 0 := by
    ext i j
    simp only [Matrix.map_apply, Statement.entrywiseDeriv, Matrix.zero_apply]
    by_cases hg : G i j = 0
    · rw [hg, _root_.map_zero]; exact residueInKappa_of_mem hk1 (zero_mem _)
    · have h1 := hstrict _ hg
      have h2 : (0 : EReal) ≤ addVal (G i j) := (norm_le_one_iff_nu _).1 (hGI i j)
      have h3 : ‖D (G i j)‖ < 1 := (norm_lt_one_iff_nu _).2 (lt_of_le_of_lt h2 h1)
      exact (residueInKappa_eq_zero_iff hk1 hk2 h3.le).2 h3
  have hdGI : Statement.IsIntegralMatrix (Statement.entrywiseDeriv D G) := fun i j => by
    by_cases hg : G i j = 0
    · simp [Statement.entrywiseDeriv, hg]
    · have h1 := hstrict _ hg
      have h2 : (0 : EReal) ≤ addVal (G i j) := (norm_le_one_iff_nu _).1 (hGI i j)
      exact ((norm_lt_one_iff_nu _).2 (lt_of_le_of_lt h2 h1)).le
  have hrelbar : G.map (residueInKappa F) * H.map (residueInKappa F) = Ab.map (residueInKappa F) * G.map (residueInKappa F) := by
    have := congrArg (fun Z => Z.map (residueInKappa F)) hrel
    rw [residueInKappa_map_add hk1 hk2 hdGI (isIntegralMatrix_mul'' hk1 hk2 hGI hint), hdG, zero_add,
      residueInKappa_map_mul hk1 hk2 hGI hint, residueInKappa_map_mul hk1 hk2 hAbI hGI] at this
    exact this

  have hGinj : ∀ v : Fin (Module.finrank Ω W) → Ω, (∀ i, v i ∈ residueCoordAlgClosure F) → v ᵥ* G.map (residueInKappa F) = 0 → v = 0 := by
    intro v hv h0
    have hvI : ∀ i, ‖v i‖ ≤ 1 := fun i => by
      by_cases h : v i = 0
      · rw [h, norm_zero]; exact zero_le_one
      · exact (hk1 _ (hv i) h).le
    set w := v ᵥ* Eb with hw
    have hwW : w ∈ W := by
      rw [hw, Matrix.vecMul_eq_sum]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hEb.1 i)
    have hcoord : ∀ j, (0 : EReal) < addVal ((w ᵥ* P⁻¹) j) := by
      intro j
      have e1 : w ᵥ* P⁻¹ = v ᵥ* G := by rw [hw, Matrix.vecMul_vecMul]
      rw [e1, ← norm_lt_one_iff_nu]
      have hI : ‖(v ᵥ* G) j‖ ≤ 1 := by
        simp only [Matrix.vecMul, dotProduct]
        exact norm_sum_le_one hk1 hk2 _ _ fun i _ => by
          rw [norm_mul]; exact mul_le_one₀ (hvI i) (norm_nonneg _) (hGI i j)
      rw [← residueInKappa_eq_zero_iff hk1 hk2 hI]
      have := congrFun h0 j
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply] at this ⊢
      rw [residueInKappa_sum hk1 hk2 _ _ fun i _ => by
        rw [norm_mul]; exact mul_le_one₀ (hvI i) (norm_nonneg _) (hGI i j)]
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [residueInKappa_mul hk1 hk2 (hvI i) (hGI i j), residueInKappa_of_mem hk1 (hv i)]
    have := (hsat w hwW v rfl 0).1 (fun j => by simpa using hcoord j)
    funext i
    have hi := this i
    by_contra hne
    have h1 := hk1 _ (hv i) hne
    have h2 : ‖v i‖ < 1 := (norm_lt_one_iff_nu _).2 (by simpa using hi)
    linarith

  rintro ⟨n, hn⟩
  set Abk : Matrix (Fin (Module.finrank Ω W)) (Fin (Module.finrank Ω W)) (residueCoordAlgClosure F) :=
    fun i j => ⟨residueInKappa F (Ab i j), residueInKappa_mem_residueCoordAlgClosure _⟩
  have hAbk : Ab.map (residueInKappa F) = Abk.map ((residueCoordAlgClosure F).val : residueCoordAlgClosure F →+* Ω) := by ext i j; rfl
  have hpowm : ∀ m : ℕ, G.map (residueInKappa F) * (H.map (residueInKappa F)) ^ m = (Ab.map (residueInKappa F)) ^ m * G.map (residueInKappa F) := by
    intro m
    induction m with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hrelbar, Matrix.mul_assoc]
  have hpow := hpowm n
  rw [hn, Matrix.mul_zero] at hpow
  have hAbn : (Ab.map (residueInKappa F)) ^ n = 0 := by
    ext i j
    have hrow : ((Ab.map (residueInKappa F)) ^ n) i ᵥ* G.map (residueInKappa F) = 0 := by
      rw [← mul_apply_row_eq_vecMul, ← hpow]; rfl
    have hk : ∀ l, ((Ab.map (residueInKappa F)) ^ n) i l ∈ residueCoordAlgClosure F := by
      intro l
      rw [hAbk]
      have : (Abk.map ((residueCoordAlgClosure F).val : residueCoordAlgClosure F →+* Ω)) ^ n = (Abk ^ n).map ((residueCoordAlgClosure F).val : residueCoordAlgClosure F →+* Ω) :=
        (((residueCoordAlgClosure F).val : residueCoordAlgClosure F →+* Ω).mapMatrix.map_pow Abk n).symm
      rw [this]; exact ((Abk ^ n) i l).2
    have := hGinj _ hk hrow
    exact congrFun this j
  have hnil : IsNilpotent (Ab.map (residueInKappa F)) := ⟨n, hAbn⟩
  have htr0 := Matrix.isNilpotent_trace_of_isNilpotent hnil
  rw [residueInKappa_map_trace hk1 hk2 hAbI] at htr0
  exact hres0 htr0.eq_zero

end Foliation.AllRanks.Local.TerminalCase

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers GoodLocus Splitting Statement Matrix
open Curves.Local.NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem norm_lt_of_nu_sub {D : Derivation k Ω Ω} {z : Ω} (hz : z ≠ 0) (h : (0 : EReal) < addVal (D z) - addVal z) :
    ‖D z‖ < ‖z‖ := by
  by_cases hD : D z = 0
  · rw [hD, norm_zero]; exact norm_pos_iff.2 hz
  · rw [nu_eq_addValReal hz, nu_eq_addValReal hD, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at h
    have hpz : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hpD : 0 < ‖D z‖ := norm_pos_iff.2 hD
    simp only [addValReal] at h
    have : Real.log ‖D z‖ < Real.log ‖z‖ := by linarith
    exact (Real.log_lt_log_iff hpD hpz).1 this

theorem norm_le_of_nu_sub {D : Derivation k Ω Ω} {z : Ω} (hz : z ≠ 0) (h : (0 : EReal) ≤ addVal (D z) - addVal z) :
    ‖D z‖ ≤ ‖z‖ := by
  by_cases hD : D z = 0
  · rw [hD, norm_zero]; exact norm_nonneg _
  · rw [nu_eq_addValReal hz, nu_eq_addValReal hD, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h
    have hpz : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hpD : 0 < ‖D z‖ := norm_pos_iff.2 hD
    simp only [addValReal] at h
    have : Real.log ‖D z‖ ≤ Real.log ‖z‖ := by linarith
    exact (Real.log_le_log_iff hpD hpz).1 this

theorem nu_lt_of_norm_lt {a b : Ω} (hb : b ≠ 0) (h : ‖a‖ < ‖b‖) : addVal b < addVal a := by
  by_cases ha : a = 0
  · rw [ha, nu_zero, nu_eq_addValReal hb]; exact EReal.coe_lt_top _
  · rw [nu_eq_addValReal hb, nu_eq_addValReal ha, EReal.coe_lt_coe_iff]
    simp only [addValReal]
    have := Real.log_lt_log (norm_pos_iff.2 ha) h
    linarith

theorem nu_lt_nu_apply_of_phi (hStd : IsStandardFramedSetup K F) (D : Derivation k Ω Ω) (hφ : (0 : EReal) ≤ derivationOrder D)
    (hφ0 : (0 : EReal) < derivationOrderOn (frameFieldAlgClosure F) (fun h => D h)) : ∀ h : Ω, h ≠ 0 → addVal h < addVal (D h) := by
  intro h h0
  have hF : F.IsMonomialFrame := hStd.2
  have hk1 : ∀ c ∈ residueCoordAlgClosure F, c ≠ 0 → ‖c‖ = 1 := isTrivialNormOn_residueCoordAlgClosure hF
  have hk2 : ∀ a : Ω, ‖a‖ ≤ 1 → ∃ c ∈ residueCoordAlgClosure F, ‖a - c‖ < 1 := fun a ha =>
    exists_residueCoordAlgClosure_near hStd.1.2.2 hF ha
  obtain ⟨-, -, -, -, -, -, -, -, -, hD1, -⟩ := allStatements_of_std K F hStd
  have : CharZero k := hStd.1.1
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have hg : addValReal h ∈ divisibleValueGroup K := hD1.1 h h0
  set g := addValReal h with hgdef
  set xg := F.valuePow g with hxg
  have hxg0 : xg ≠ 0 := hF.valuePow_ne_zero g hg
  have hxgv : addValReal xg = g := hF.addValReal_valuePow g hg
  have hnxg : ‖xg‖ = ‖h‖ := by
    have e1 : Real.log ‖xg‖ = Real.log ‖h‖ := by
      have := hxgv; simp only [addValReal, hgdef] at this; linarith
    exact Real.log_injOn_pos (Set.mem_Ioi.2 (norm_pos_iff.2 hxg0)) (Set.mem_Ioi.2 (norm_pos_iff.2 h0)) e1
  set u := h / xg with hu
  have hnu : ‖u‖ = 1 := by rw [hu, norm_div, hnxg, div_self (norm_ne_zero_iff.2 h0)]
  obtain ⟨c0, hc0, hc0u⟩ := hk2 u hnu.le
  have hc00 : c0 ≠ 0 := by
    intro e; rw [e, sub_zero, hnu] at hc0u; exact lt_irrefl _ hc0u
  have hnc0 : ‖c0‖ = 1 := hk1 c0 hc0 hc00
  set h' := u / c0 - 1 with hh'
  have hnh' : ‖h'‖ < 1 := by
    have e : h' = (u - c0) / c0 := by rw [hh', sub_div, div_self hc00]
    rw [e, norm_div, hnc0, div_one]; exact hc0u
  have hdecomp : h = (c0 * xg) * (1 + h') := by
    rw [hh', hu]; field_simp; ring
  set z := c0 * xg with hz
  have hz0 : z ≠ 0 := mul_ne_zero hc00 hxg0
  have hzL : z ∈ frameFieldAlgClosure F := mul_mem (residueCoordAlgClosure_le_frameFieldAlgClosure hc0) (xpow_mem_frameFieldAlgClosure hF hg)
  have hnz : ‖z‖ = ‖h‖ := by rw [hz, norm_mul, hnc0, _root_.one_mul, hnxg]
  have hDz : ‖D z‖ < ‖z‖ := by
    refine norm_lt_of_nu_sub hz0 (lt_of_lt_of_le hφ0 ?_)
    exact Foliation.Curves.Local.ThickTowers.derivationOrderOn_le_of_mem hzL hz0
  have hDh' : ‖D h'‖ < 1 := by
    by_cases hh'0 : h' = 0
    · rw [hh'0, _root_.map_zero, norm_zero]; exact one_pos
    · have := norm_le_of_nu_sub hh'0 (le_trans hφ (iInf₂_le h' hh'0))
      exact lt_of_le_of_lt this hnh'
  have h1h' : ‖1 + h'‖ ≤ 1 := le_trans (IsUltrametricDist.norm_add_le_max _ _) (by
    rw [norm_one]; exact max_le le_rfl hnh'.le)
  have hDh : D h = D z * (1 + h') + z * D h' := by
    rw [hdecomp, Derivation.leibniz, smul_eq_mul, smul_eq_mul, _root_.map_add, Derivation.map_one_eq_zero, zero_add]
    ring
  have hlt : ‖D h‖ < ‖h‖ := by
    rw [hDh]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul]
      calc ‖D z‖ * ‖1 + h'‖ ≤ ‖D z‖ * 1 := by gcongr
        _ < ‖h‖ := by rw [_root_.mul_one, ← hnz]; exact hDz
    · rw [norm_mul, hnz]
      calc ‖h‖ * ‖D h'‖ < ‖h‖ * 1 := by gcongr
        _ = ‖h‖ := _root_.mul_one _
  exact nu_lt_of_norm_lt h0 hlt

end Foliation.AllRanks.Local.TerminalCase
