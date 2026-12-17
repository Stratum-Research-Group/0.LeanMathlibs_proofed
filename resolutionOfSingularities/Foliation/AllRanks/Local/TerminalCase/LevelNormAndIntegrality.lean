import Foliation.AllRanks.Local.TerminalCase.Statement.FrameAndLattices
import Foliation.AllRanks.Local.Splitting.TauSeminormAndSymmetry
import Foliation.AllRanks.Local.Splitting.LatticeInterSubspace
import Foliation.AllRanks.Local.Splitting.TraceLatticeChange
import Foliation.Algebra.CyclicVector

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers SplittingOperator Local.Statement Splitting Statement Matrix

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem le_nu_sum {ι : Type*} (s : Finset ι) (f : ι → Ω) (t : EReal) (h : ∀ i ∈ s, t ≤ addVal (f i)) :
    t ≤ addVal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Curves.Local.NormalModule.nu_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) (Curves.Local.NormalModule.min_nu_le_nu_add _ _)

theorem nu_nonneg_of_norm_le_one' {a : Ω} (h : ‖a‖ ≤ 1) : (0 : EReal) ≤ addVal a := by
  have := (le_nu_iff a 0).2 (by simpa using h)
  simpa using this

theorem norm_le_one_of_nu_nonneg' {a : Ω} (h : (0 : EReal) ≤ addVal a) : ‖a‖ ≤ 1 := by
  have := (le_nu_iff a 0).1 (by simpa using h)
  simpa using this

theorem iInf_nu_le_nu_vecMul_of_isIntegralMatrix {m n : Type} [Fintype m] (c : m → Ω) (W : Matrix m n Ω) (hW : IsIntegralMatrix W) (j : n) :
    ⨅ i, addVal (c i) ≤ addVal ((c ᵥ* W) j) := by
  show _ ≤ addVal (∑ i, c i * W i j)
  refine le_nu_sum _ _ _ fun i _ => ?_
  rw [Curves.Local.NormalModule.nu_mul]
  calc ⨅ i, addVal (c i) ≤ addVal (c i) := iInf_le _ i
    _ = addVal (c i) + 0 := (add_zero _).symm
    _ ≤ addVal (c i) + addVal (W i j) := add_le_add (le_refl _) (nu_nonneg_of_norm_le_one' (hW i j))

noncomputable def minColumnValue {ρ : ℕ} {ι : Type} [Fintype ι] (col : ι → Fin ρ → Ω) (X : Fin ρ → Ω) : EReal :=
  ⨅ i, addVal (∑ j, X j * col i j)

theorem exists_orthogonal_basis_of_minColumnValue {ρ : ℕ} {ι : Type} [Fintype ι] (col : ι → Fin ρ → Ω)
    (hinj : ∀ X : Fin ρ → Ω, minColumnValue col X = ⊤ → X = 0) :
    ∃ P : Matrix (Fin ρ) (Fin ρ) Ω, IsUnit P.det ∧ ∀ c : Fin ρ → Ω, minColumnValue col (c ᵥ* P) = ⨅ j, addVal (c j) := by
  classical
  let N := Fintype.card ι
  let e : ι ≃ Fin N := Fintype.equivFin ι
  let Lm : Matrix (Fin ρ) (Fin N) Ω := fun j n => col (e.symm n) j
  have hf : ∀ X, minColumnValue col X = ⨅ n, addVal ((X ᵥ* Lm) n) := by
    intro X
    rw [minColumnValue, ← e.symm.iInf_comp]
    rfl
  let ℓ := Matrix.vecMulLinear Lm
  have hinjℓ : Function.Injective ℓ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    apply hinj
    rw [hf]
    have : X ᵥ* Lm = 0 := by simpa [ℓ, Matrix.vecMulLinear_apply] using hX
    simp [this, Curves.Local.NormalModule.nu_zero]
  let V := LinearMap.range ℓ
  have hrank : Module.finrank Ω V = ρ := by
    rw [LinearMap.finrank_range_of_inj hinjℓ]; simp
  have key : ∀ (d : ℕ) (E : Matrix (Fin d) (Fin N) Ω), d = ρ → IsLatticeInterBasis 1 V E →
      (∀ w ∈ V, ∀ c : Fin d → Ω, w = c ᵥ* E → ∀ t : EReal,
        (∀ j, t ≤ addVal ((w ᵥ* (1 : Matrix (Fin N) (Fin N) Ω)⁻¹) j)) → ∀ i, t ≤ addVal (c i)) →
      ∃ P : Matrix (Fin ρ) (Fin ρ) Ω, IsUnit P.det ∧
        ∀ c : Fin ρ → Ω, minColumnValue col (c ᵥ* P) = ⨅ j, addVal (c j) := by
    intro d E₀ hd hE₀ h3₀
    subst hd
    have hpre : ∀ i : Fin d, ∃ Y : Fin d → Ω, Y ᵥ* Lm = E₀ i := fun i => by
      obtain ⟨Y, hY⟩ := LinearMap.mem_range.1 (hE₀.1 i)
      exact ⟨Y, by simpa [ℓ, Matrix.vecMulLinear_apply] using hY⟩
    obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin d) (Fin d) Ω, ∀ i, P i ᵥ* Lm = E₀ i :=
      ⟨fun i => (hpre i).choose, fun i => (hpre i).choose_spec⟩
    have hPL : P * Lm = E₀ := by
      ext i n
      rw [← hP i]
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
    have hEint : IsIntegralMatrix E₀ := fun i n => by
      have := hE₀.2.2.1 i n
      simpa [MemRowLattice, IsIntegralVector] using this
    have hortho : ∀ c : Fin d → Ω, minColumnValue col (c ᵥ* P) = ⨅ j, addVal (c j) := by
      intro c
      rw [hf, Matrix.vecMul_vecMul, hPL]
      apply le_antisymm
      · refine le_iInf fun i => h3₀ (c ᵥ* E₀) ⟨c ᵥ* P, ?_⟩ c rfl _ (fun j => ?_) i
        · simp [ℓ, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, hPL]
        · simp only [inv_one, Matrix.vecMul_one]
          exact iInf_le _ j
      · exact le_iInf fun n => iInf_nu_le_nu_vecMul_of_isIntegralMatrix c E₀ hEint n
    refine ⟨P, ?_, hortho⟩
    have hinjP : Function.Injective fun v : Fin d → Ω => v ᵥ* P := by
      intro v w hvw
      have h0 : (v - w) ᵥ* P = 0 := by
        simp only at hvw
        rw [Matrix.sub_vecMul, hvw, sub_self]
      have := hortho (v - w)
      rw [h0, minColumnValue] at this
      simp only [Pi.zero_apply, MulZeroClass.zero_mul, Finset.sum_const_zero, Curves.Local.NormalModule.nu_zero, iInf_top] at this
      funext j
      have hj : addVal ((v - w) j) = ⊤ := top_le_iff.1 (le_trans (le_of_eq this) (iInf_le _ j))
      exact sub_eq_zero.1 (Curves.Local.ThickTowers.nu_eq_top_iff'.1 hj)
    exact (Matrix.isUnit_iff_isUnit_det P).1 (Matrix.vecMul_injective_iff_isUnit.1 hinjP)
  obtain ⟨E, hE, -, h3⟩ := latticeInterSubspace_basis Ω ‹IsUltrametricDist Ω› N 1 (by simp) V
  exact key _ E hrank hE (fun w hw c hc t ht => (h3 w hw c hc t).2 ht)

theorem nonneg_iff_memRowLattice_of_orthogonal {ρ : ℕ} (f : (Fin ρ → Ω) → EReal) (P : Matrix (Fin ρ) (Fin ρ) Ω) (hP : IsUnit P.det)
    (ho : ∀ c : Fin ρ → Ω, f (c ᵥ* P) = ⨅ j, addVal (c j)) (X : Fin ρ → Ω) : 0 ≤ f X ↔ MemRowLattice P X := by
  have hX : X = (X ᵥ* P⁻¹) ᵥ* P := by rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul P hP, Matrix.vecMul_one]
  conv_lhs => rw [hX, ho]
  rw [le_iInf_iff]
  exact ⟨fun h i => norm_le_one_of_nu_nonneg' (h i), fun h i => nu_nonneg_of_norm_le_one' (h i)⟩

theorem orthogonal_of_lattice_basis {ρ : ℕ} (f : (Fin ρ → Ω) → EReal) (P : Matrix (Fin ρ) (Fin ρ) Ω) (hP : IsUnit P.det)
    (ho : ∀ c : Fin ρ → Ω, f (c ᵥ* P) = ⨅ j, addVal (c j)) (P' : Matrix (Fin ρ) (Fin ρ) Ω) (hP' : IsUnit P'.det)
    (hL : ∀ X, 0 ≤ f X ↔ MemRowLattice P' X) : ∀ c : Fin ρ → Ω, f (c ᵥ* P') = ⨅ j, addVal (c j) := by
  classical
  have hsingle : ∀ (Q : Matrix (Fin ρ) (Fin ρ) Ω), IsUnit Q.det → ∀ i, MemRowLattice Q (Q i) := by
    intro Q hQ i
    have e : Q i ᵥ* Q⁻¹ = Pi.single i 1 := by
      have h1 : Pi.single i 1 ᵥ* Q = Q i := Matrix.single_one_vecMul i Q
      rw [← h1, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv Q hQ, Matrix.vecMul_one]
    intro j
    rw [e]
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have hU : IsIntegralMatrix (P' * P⁻¹) := by
    intro i j
    have h1 : MemRowLattice P (P' i) := (nonneg_iff_memRowLattice_of_orthogonal f P hP ho (P' i)).1 ((hL (P' i)).2 (hsingle P' hP' i))
    have := h1 j
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using this
  have hW : IsIntegralMatrix (P * P'⁻¹) := by
    intro i j
    have h1 : MemRowLattice P' (P i) := (hL (P i)).1 ((nonneg_iff_memRowLattice_of_orthogonal f P hP ho (P i)).2 (hsingle P hP i))
    have := h1 j
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using this
  intro c
  have e1 : c ᵥ* P' = (c ᵥ* (P' * P⁻¹)) ᵥ* P := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP, Matrix.mul_one]
  have e2 : (c ᵥ* (P' * P⁻¹)) ᵥ* (P * P'⁻¹) = c := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_assoc, ← Matrix.mul_assoc P⁻¹, Matrix.nonsing_inv_mul P hP,
      Matrix.one_mul, Matrix.mul_nonsing_inv P' hP', Matrix.vecMul_one]
  rw [e1, ho]
  apply le_antisymm
  · refine le_iInf fun j => ?_
    have := iInf_nu_le_nu_vecMul_of_isIntegralMatrix (c ᵥ* (P' * P⁻¹)) (P * P'⁻¹) hW j
    rwa [e2] at this
  · exact le_iInf fun j => iInf_nu_le_nu_vecMul_of_isIntegralMatrix c (P' * P⁻¹) hU j

theorem tau_eq_minColumnValue {K : IntermediateField k Ω} {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) {Ξ : Type} [AddCommGroup Ξ]
    (D : TerminalCoordData k Ω Ξ) :
    ∃ (ι : Type) (_ : Fintype ι) (col : ι → Fin D.algebroid.ρ → Ω), ∀ X, D.tauSeminorm F X = minColumnValue col X := by
  refine ⟨((Fin F.valueRank ⊕ Fin F.residueTrdeg) ⊕ Fin D.algebroid.numBoundary) ⊕ (Fin D.decomp₁.numPieces ⊕ Fin D.decomp₂.numPieces), inferInstance,
    Sum.elim (Sum.elim (Sum.elim (fun l j => D.algebroid.basisAnchor j (F.valueCoord l) / F.valueCoord l) (fun l j => D.algebroid.basisAnchor j (F.residueCoord l)))
      (fun i j => D.algebroid.boundaryCoeff j i)) (Sum.elim (fun a j => D.decomp₁.twistForm a j) (fun a j => D.decomp₂.twistForm a j)), fun X => ?_⟩
  rw [TerminalCoordData.tauSeminorm, tauSeminorm_eq_min hStd, minColumnValue]
  simp only [iInf_sum, Sum.elim_inl, Sum.elim_inr]

theorem tau_isNorm (K : IntermediateField k Ω) (F : MonomialFrame K) : DerivNormIsLatticeNorm K F := by
  intro hStd Ξ _ _ D hD
  have hD11 := tauSeminorm_properties K F hStd D.algebroid D.module₁ D.module₂ D.decomp₁ D.decomp₂ hD.isAlgebroid
  have hfin : ∀ X, X ≠ 0 → D.tauSeminorm F X < ⊤ := tauSeminorm_lt_top_of_terminal K F hStd D.algebroid D.module₁ D.module₂ D.decomp₁ D.decomp₂ hD.isAlgebroid
    hD.flat₁ hD.flat₂ hD.noNilpotent hD.decomp₁_isTurrittin hD.decomp₂_isTurrittin hD.tauSeminorm_le_anchorOrder
  obtain ⟨ι, _, col, hcol⟩ := tau_eq_minColumnValue hStd D
  have hinj : ∀ X, minColumnValue col X = ⊤ → X = 0 := by
    intro X hX
    by_contra h
    have := hfin X h
    rw [hcol, hX] at this
    exact lt_irrefl _ this
  obtain ⟨P, hPu, hPo⟩ := exists_orthogonal_basis_of_minColumnValue col hinj
  have ho : ∀ c, D.tauSeminorm F (c ᵥ* P) = ⨅ j, addVal (c j) := fun c => by rw [hcol]; exact hPo c
  refine ⟨fun X hX => ?_, fun h X _ => hD11.2.1 h X, hD11.1, ⟨P, hPu, nonneg_iff_memRowLattice_of_orthogonal _ P hPu ho⟩, ?_⟩
  · rcases hD11.2.2 X with h | ⟨g, hg, h⟩
    · exact absurd h (ne_of_lt (hfin X hX))
    · exact ⟨g, hg, h⟩
  · intro P' hP'
    exact orthogonal_of_lattice_basis _ P hPu ho P' hP'.1 hP'.2

section L2

noncomputable def derivationToInt (D : Derivation k Ω Ω) : Derivation ℤ Ω Ω :=
  Derivation.mk' ((D : Ω →ₗ[k] Ω) : Ω →+ Ω).toIntLinearMap (fun a b => by
    simp [D.leibniz])

@[simp] theorem derivationToInt_apply (D : Derivation k Ω Ω) (a : Ω) : derivationToInt D a = D a := rfl

noncomputable def connectionAddHom (D : Derivation k Ω Ω) {q : ℕ} (B : Matrix (Fin q) (Fin q) Ω) :
    (Fin q → Ω) →+ (Fin q → Ω) where
  toFun := nablaVec D B
  map_zero' := by funext j; simp [nablaVec]
  map_add' v w := by funext j; simp [nablaVec, Matrix.add_vecMul]; ring

theorem exists_cyclicVector_of_ne_zero [CharZero Ω] (D : Derivation k Ω Ω) (hD : D ≠ 0) {q : ℕ} (B : Matrix (Fin q) (Fin q) Ω) :
    ∃ v α : Fin q → Ω, IsCyclicVectorData D B v α := by
  have hδ : derivationToInt D ≠ 0 := by
    intro h
    apply hD
    ext a
    have := congrArg (fun δ : Derivation ℤ Ω Ω => δ a) h
    simpa using this
  have hL : ∀ (g : Ω) (m : Fin q → Ω), connectionAddHom D B (g • m) = derivationToInt D g • m + g • connectionAddHom D B m := by
    intro g m
    funext j
    simp only [connectionAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, nablaVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.smul_vecMul, D.leibniz, derivationToInt_apply]
    simp [_root_.mul_add]
    ring
  obtain ⟨m, b, hb⟩ := Algebra.cyclicVectorExists Ω (Fin q → Ω) (derivationToInt D) (connectionAddHom D B) hδ hL
  have key : ∀ (n : ℕ) (b : Module.Basis (Fin n) Ω (Fin q → Ω)), n = q →
      (∀ i : Fin n, b i = (⇑(connectionAddHom D B))^[(i : ℕ)] m) → ∃ v α : Fin q → Ω, IsCyclicVectorData D B v α := by
    intro n b hn hb
    subst hn
    refine ⟨m, -(b.repr ((nablaVec D B)^[n] m)), ?_, ?_⟩
    · have : (fun i : Fin n => (nablaVec D B)^[(i : ℕ)] m) = ⇑b := funext fun i => (hb i).symm
      rw [this]; exact b.linearIndependent
    · have h := b.sum_repr ((nablaVec D B)^[n] m)
      simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, neg_neg]
      refine h.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [hb i]; rfl
  exact key _ b (Module.finrank_fin_fun Ω) hb

theorem cyclicSlope_eq_top_or_mem_divisibleValueGroup {K : IntermediateField k Ω} (hS : IsCompletedAlgClosureSetup K) {q : ℕ} (α : Fin q → Ω) :
    cyclicSlope α = ⊤ ∨ ∃ s ∈ divisibleValueGroup K, cyclicSlope α = ((s : ℝ) : EReal) := by
  classical
  rcases isEmpty_or_nonempty (Fin q) with hq | hq
  · left; simp [cyclicSlope]
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min (fun j : Fin q =>
    (if α j = 0 then (⊤ : EReal) else ((addValReal (α j) / ((q : ℝ) - (j : ℕ)) : ℝ) : EReal)))
  have e : cyclicSlope α = (if α j₀ = 0 then (⊤ : EReal) else ((addValReal (α j₀) / ((q : ℝ) - (j₀ : ℕ)) : ℝ) : EReal)) :=
    le_antisymm (iInf_le _ j₀) (le_iInf hj₀)
  by_cases h0 : α j₀ = 0
  · left; rw [e, if_pos h0]
  · right
    refine ⟨addValReal (α j₀) / ((q : ℝ) - (j₀ : ℕ)), ?_, by rw [e, if_neg h0]⟩
    have hmem := addValReal_mem_divisibleValueGroup_of_isCompletedAlgClosureSetup hS h0
    have := Submodule.smul_mem (divisibleValueGroup K) ((1 : ℚ) / ((q : ℚ) - (j₀ : ℕ))) hmem
    convert this using 1
    rw [Rat.smul_def]
    push_cast
    ring

theorem phi_zero_derivation : derivationOrder (0 : Derivation k Ω Ω) = ⊤ := by
  refine le_antisymm le_top (le_iInf₂ fun h hh => ?_)
  simp only [Derivation.zero_apply, Curves.Local.NormalModule.nu_zero]
  rw [nu_eq_addValReal hh]
  exact le_of_eq (EReal.top_sub_coe _).symm

theorem minEigenvalueVal_eq_top_of_isNilpotent {q : ℕ} {B : Matrix (Fin q) (Fin q) Ω} (hB : IsNilpotent B) : minEigenvalueVal B = ⊤ := by
  have h1 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hB
  have h2 : B.charpoly = Polynomial.X ^ Fintype.card (Fin q) := sub_eq_zero.1 (IsNilpotent.eq_zero h1)
  refine le_antisymm le_top (le_iInf₂ fun μ hμ => ?_)
  rw [h2, Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_X] at hμ
  have : μ = 0 := by
    by_contra h
    exact pow_ne_zero _ h hμ
  rw [this, Curves.Local.NormalModule.nu_zero]

theorem gauge_add_smul_one {q : ℕ} (D : Derivation k Ω Ω) (B P : Matrix (Fin q) (Fin q) Ω) (hP : IsUnit P.det)
    (c : Ω) : Statement.gaugeTransform D (B + c • (1 : Matrix (Fin q) (Fin q) Ω)) P = Statement.gaugeTransform D B P + c • 1 := by
  unfold Statement.gaugeTransform
  rw [Matrix.mul_add, ← add_assoc, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_nonsing_inv P hP]

theorem mge_add_smul_one {q : ℕ} {G : Matrix (Fin q) (Fin q) Ω} {t : EReal} (hG : EntriesValueGe G t) {c : Ω}
    (hc : t ≤ addVal c) : EntriesValueGe (G + c • (1 : Matrix (Fin q) (Fin q) Ω)) t := by
  intro i j
  refine le_trans (le_min (hG i j) ?_) (Curves.Local.NormalModule.min_nu_le_nu_add _ _)
  by_cases h : i = j
  · subst h; simpa using hc
  · simp [Matrix.one_apply_ne h, Curves.Local.NormalModule.nu_zero]

theorem hat_mem_boundedDerivations {A : AlgebroidData k Ω} (hA : A.IsLieRinehart) (X : Fin A.ρ → Ω) : A.anchor X ∈ Curves.Local.Derivations.boundedDerivations k Ω :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hA.basisAnchor_mem j)

theorem exists_piece_basis_connection_level_ge {K : IntermediateField k Ω} {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) (h9 : ScaledCompanionBasisIsBasis K F)
    (h9b : LinearConnBasisOfEigenvalueBound K F) {A : AlgebroidData k Ω} (hA : A.IsLieRinehart) {M : AlgebroidModule A} (T : TurrittinDecomp M) (hT : T.IsTurrittin F)
    (X : Fin A.ρ → Ω) (hX : X ≠ 0) (t : ℝ) (ht : t ∈ divisibleValueGroup K) (hphi : ((t : ℝ) : EReal) ≤ A.anchorOrder X)
    (hphi0 : ((t : ℝ) : EReal) ≤ A.anchorOrderOnBase F X) (a : Fin T.numPieces) (hb : ((t : ℝ) : EReal) ≤ addVal (T.twistFormApply a X)) :
    ∃ P : Matrix (Fin (T.pieceDim a)) (Fin (T.pieceDim a)) Ω, IsUnit P.det ∧
      EntriesValueGe (Statement.gaugeTransform (A.anchor X) (∑ j, X j • T.pieceMatrix a j) P) ((t : ℝ) : EReal) := by
  have hS : IsCompletedAlgClosureSetup K := hStd.1.2.2
  have : CharZero k := hStd.1.1
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  set B' : Matrix (Fin (T.pieceDim a)) (Fin (T.pieceDim a)) Ω := (T.piece a).connMatrixAt X with hB'
  have hBm : (∑ j, X j • T.pieceMatrix a j) = B' + T.twistFormApply a X • (1 : Matrix (Fin (T.pieceDim a)) (Fin (T.pieceDim a)) Ω) := by
    rw [hB', turrittinDecomp_piece_connMatrixAt, sub_add_cancel]
  have hun := hT.piece_not_sees a X
  suffices H : ∃ P : Matrix (Fin (T.pieceDim a)) (Fin (T.pieceDim a)) Ω, IsUnit P.det ∧
      EntriesValueGe (Statement.gaugeTransform (A.anchor X) B' P) ((t : ℝ) : EReal) by
    obtain ⟨P, hP, hG⟩ := H
    refine ⟨P, hP, ?_⟩
    rw [hBm, gauge_add_smul_one _ _ _ hP]
    exact mge_add_smul_one hG hb
  by_cases hD : A.anchor X = 0
  · have hnil : IsNilpotent B' := by
      by_contra hn
      obtain ⟨s, hs, hse⟩ := minEigenvalueVal_mem_divisibleValueGroup hS hn
      apply hun s
      refine ⟨hX, ⟨hat_mem_boundedDerivations hA X, hs, Or.inl ?_⟩, Or.inr ⟨hD, hse⟩⟩
      rw [hD, phi_zero_derivation]; exact EReal.coe_lt_top s
    obtain ⟨P, hP, hG⟩ := h9b hStd (T.pieceDim a) B' t ht (by rw [minEigenvalueVal_eq_top_of_isNilpotent hnil]; exact le_top)
    exact ⟨P, hP, by rw [hD]; exact hG⟩
  · obtain ⟨v, α, hcyc⟩ := exists_cyclicVector_of_ne_zero (A.anchor X) hD B'
    have hts : ((t : ℝ) : EReal) ≤ cyclicSlope α := by
      by_contra hlt
      push Not at hlt
      rcases cyclicSlope_eq_top_or_mem_divisibleValueGroup hS α with h | ⟨s, hs, hse⟩
      · rw [h] at hlt; exact not_top_lt hlt
      apply hun s
      refine ⟨hX, ⟨hat_mem_boundedDerivations hA X, hs, Or.inl ?_⟩, Or.inl ⟨hD, v, α, hcyc, hse⟩⟩
      rw [← hse]
      exact lt_of_lt_of_le hlt hphi
    exact ⟨_, (h9 hStd (A.anchor X) _ B' v α t hcyc ht).1,
      (h9 hStd (A.anchor X) _ B' v α t hcyc ht).2.2.2.2 hts hphi0⟩

theorem connection_level_ge_tau_of_valuation_bounds (K : IntermediateField k Ω) (F : MonomialFrame K) (h9 : ScaledCompanionBasisIsBasis K F) (h9b : LinearConnBasisOfEigenvalueBound K F) :
    ConnectionBasisBoundedByNorm K F := by
  intro hStd Ξ _ _ D hD X hX
  obtain ⟨t, ht, hte⟩ := (tau_isNorm K F hStd Ξ D hD).1 X hX
  have htau : D.tauSeminorm F X = min (D.algebroid.horizontalOrder F X) (min (D.decomp₁.minTwistFormVal X) (D.decomp₂.minTwistFormVal X)) := rfl
  have hphi : ((t : ℝ) : EReal) ≤ D.algebroid.anchorOrder X := hte ▸ hD.tauSeminorm_le_anchorOrder X hX
  have hhor : ((t : ℝ) : EReal) ≤ D.algebroid.horizontalOrder F X := by rw [← hte, htau]; exact min_le_left _ _
  have hphi0 : ((t : ℝ) : EReal) ≤ D.algebroid.anchorOrderOnBase F X := le_trans hhor (min_le_left _ _)
  constructor
  · intro a
    have hb : ((t : ℝ) : EReal) ≤ addVal (D.decomp₁.twistFormApply a X) := by
      rw [← hte, htau]
      exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (iInf_le _ a))
    rw [hte]
    exact exists_piece_basis_connection_level_ge hStd h9 h9b hD.isAlgebroid D.decomp₁ hD.decomp₁_isTurrittin X hX t ht hphi hphi0 a hb
  · intro a
    have hb : ((t : ℝ) : EReal) ≤ addVal (D.decomp₂.twistFormApply a X) := by
      rw [← hte, htau]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (iInf_le _ a))
    rw [hte]
    exact exists_piece_basis_connection_level_ge hStd h9 h9b hD.isAlgebroid D.decomp₂ hD.decomp₂_isTurrittin X hX t ht hphi hphi0 a hb

end L2

end Foliation.AllRanks.Local.TerminalCase
