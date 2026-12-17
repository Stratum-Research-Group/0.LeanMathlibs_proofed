import Foliation.AllRanks.Local.LieAlgebroid.RationalIsotropyCombinations

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

set_option linter.style.haveILetI false

open IsLocalRing Curves.Local.Derivations Curves.Local.ThickTowers Statement.RationalCharts Slicing LieAlgebroid Splitting

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

theorem boundaryRow_residue [CharZero k] {n ρ : ℕ} (hV : D.IsValidWithoutGoodOrDensity n ρ) {X : Fin ρ → Derivation k E E}
    {ab : Fin ρ → Fin D.numBoundary → Ω} (hab : IsResidueBoundaryCoefficients D X ab) (θ : Derivation k E E) (cc : Fin ρ → E)
    (hccO : ∀ j, cc j ∈ D.boundaryNormalization) (hccE : θ = ∑ j, cc j • X j) (i : Fin D.numBoundary) (w : E) (hwO : w ∈ D.boundaryNormalization)
    (hw : θ (D.n i) = w * D.n i) :
    TerminalCase.sharpResidue D w = ∑ j, TerminalCase.sharpResidue D (cc j) * ab j i := by
  haveI := isLocalRing_boundaryNormalization hV
  have hn0 : D.n i ≠ 0 := TerminalCase.n_ne_zero_of_isValidWithoutGoodOrDensity hV i
  have hwe : w = ∑ j, cc j * (X j (D.n i) / D.n i) := by
    have : w = θ (D.n i) / D.n i := by rw [hw, mul_div_cancel_right₀ _ hn0]
    rw [this, hccE, derivation_finsetSum_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc]
  refine TerminalCase.sharpResidue_eq hV hwO ?_
  rw [hwe]
  exact isResidue_sum hV Finset.univ _ _ fun j _ => isResidue_mul hV (TerminalCase.sharpResidue_spec hV (hccO j)) (hab j i)

theorem complementBlock_residue [CharZero k] {n ρ : ℕ} {ch : FrameAndBasisChoice D ρ} (hok : ch.IsAdmissible n) {B2 : Fin ρ → Matrix (Fin ch.complementLength) (Fin ch.complementLength) Ω}
    (hB2 : IsConnectionMatrixSecondNormal D ch.basis ch.complement B2) (θ : Derivation k E E) (cc : Fin ρ → E) (hccO : ∀ j, cc j ∈ D.boundaryNormalization)
    (hccE : θ = ∑ j, cc j • ch.basis j) (l : Fin ch.complementLength) (gn : Fin D.numBoundary → E) (gl : Fin ch.complementLength → E)
    (hgn : ∀ i, gn i ∈ D.boundaryNormalization) (hgl : ∀ l', gl l' ∈ D.boundaryNormalization)
    (hθ : θ (ch.complement l) = ∑ i, gn i * D.n i + ∑ l', gl l' * ch.complement l') (l' : Fin ch.complementLength) :
    TerminalCase.sharpResidue D (gl l') = ∑ j, TerminalCase.sharpResidue D (cc j) * B2 j l l' := by
  have hV : D.IsValidWithoutGoodOrDensity n ρ := hok.isValid.1.toIsValidWithoutGoodOrDensity
  haveI := isLocalRing_boundaryNormalization hV
  choose bb hbbO hbbJ hbbR using fun j => hB2 j l
  let Q : Fin ch.complementLength → E := fun l' => gl l' - ∑ j, cc j * bb j l'
  have hQO : ∀ l', Q l' ∈ D.boundaryNormalization := fun l' =>
    D.boundaryNormalization.sub_mem (hgl l') (D.boundaryNormalization.sum_mem fun j _ => D.boundaryNormalization.mul_mem (hccO j) (hbbO j l'))
  have hQJ : MemMaxSqAddBoundary D (∑ l', Q l' * ch.complement l') := by
    have e : ∑ l', Q l' * ch.complement l' =
        ∑ j, cc j * (ch.basis j (ch.complement l) - ∑ l', bb j l' * ch.complement l') - ∑ i, D.n i * gn i := by
      have h1 : θ (ch.complement l) = ∑ j, cc j * ch.basis j (ch.complement l) := by
        rw [hccE, derivation_finsetSum_apply]; simp only [Derivation.smul_apply, smul_eq_mul]
      have h2 : ∑ l', gl l' * ch.complement l' = ∑ j, cc j * ch.basis j (ch.complement l) - ∑ i, D.n i * gn i := by
        rw [← h1, hθ]; simp only [mul_comm (gn _)]; ring
      simp only [Q, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, h2, mul_sub, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      simp only [mul_assoc]; ring
    rw [e]
    refine memMaxSqAddBoundary_sub (memMaxSqAddBoundary_sum _ _ fun j _ => memMaxSqAddBoundary_mul_left (hccO j) (hbbJ j))
      (memMaxSqAddBoundary_sum _ _ fun i _ => memMaxSqAddBoundary_boundary_mul (hgn i) (boundary_mem_boundaryNormalization_of_completion hok.isParameterCompletion i))
  have hQm := secondConnection_coefficients_isInMaximalIdeal hok.isParameterCompletion Q hQO hQJ l'
  refine TerminalCase.sharpResidue_eq hV (hgl l') ?_
  have hg : gl l' = ∑ j, cc j * bb j l' + Q l' := by simp only [Q]; ring
  have hr := isResidue_add hV (isResidue_sum hV Finset.univ _ _ fun j _ => isResidue_mul hV (TerminalCase.sharpResidue_spec hV (hccO j)) (hbbR j l'))
    ((isResidue_zero_iff_isInMaximalIdeal hV (hQO l')).2 hQm)
  rw [add_zero, ← hg] at hr
  exact hr

theorem isotropy_acts_without_nilpotents : IsotropyActsWithoutNilpotents.{u} := by
  intro k Ω E _ _ _ _ _ _ _ n ρ D ch hok hcont bd hbd
  classical
  intro Y hYiso hYnil
  have hV : D.IsValidWithoutGoodOrDensity n ρ := hok.isValid.1.toIsValidWithoutGoodOrDensity
  haveI hloc := isLocalRing_boundaryNormalization hV
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  obtain ⟨-, nbD, hnbD, -, hGG, -⟩ := Assembly.boundaryNormalizationIsRegularOfValid_holds k Ω E D n ρ hok.isValid.1
  obtain ⟨hlGG, -, -, s, c, X', f, a, hii, hcc, hrel, hSG⟩ := hGG
  obtain ⟨hreg, nb, lb, hnb, hlb, hspan, hdim⟩ := hok.isParameterCompletion.isRegularSystem
  haveI := hreg
  have hnbe : nb = nbD := funext fun i => Subtype.ext ((hnb i).trans (hnbD i).symm)
  subst hnbe
  set r0 := TerminalCase.sharpResidue D with hr0
  let u : Fin D.numBoundary ⊕ Fin ch.complementLength → D.boundaryNormalization := Sum.elim nb lb
  have hspan' : Ideal.span (Set.range u) = maximalIdeal D.boundaryNormalization := by
    show Ideal.span (Set.range (Sum.elim nb lb)) = _
    rw [Set.Sum.elim_range]; exact hspan
  have hdim' : (((Fintype.card (Fin D.numBoundary ⊕ Fin ch.complementLength) : ℕ) : ℕ∞) : WithBot ℕ∞) = ringKrullDim D.boundaryNormalization := by
    simpa [Fintype.card_sum] using hdim
  have htang : ∀ X ∈ logFoliationOn D.K D.F D.boundaryNormalization nb, ∀ z ∈ maximalIdeal D.boundaryNormalization, X z ∈ maximalIdeal D.boundaryNormalization := by
    intro X hX z hz
    obtain ⟨θ, hθT, rfl⟩ := exists_restrictDerivationOsharp_eq hnb hX
    exact (isInMaximalIdeal_iff _).1 ((hcont θ hθT).1 z ((isInMaximalIdeal_iff z.2).2 hz))
  obtain ⟨P, P', h1, h2, h3⟩ :=
    isotropyMatrices_changeBasis (logFoliationOn D.K D.F D.boundaryNormalization nb) X' f a hcc hii.1 hrel htang u hspan' hdim'

  have hθex : ∀ t, ∃ (θ : Derivation k E E) (hθ : IsFoliationLogDerivation D θ), restrictDerivationOsharp D θ hθ.2.1 = X' t := fun t =>
    exists_restrictDerivationOsharp_eq hnb (hii.1 t).1
  choose θ hθT hθr using hθex
  have hcex : ∀ t, ∃ cc : Fin ρ → E, (∀ j, cc j ∈ D.boundaryNormalization) ∧ θ t = ∑ j, cc j • ch.basis j := fun t =>
    hok.isHomogeneousBasis.spans _ (hθT t)
  choose cc hccO hccE using hcex

  obtain ⟨S, cY, hYdec, hparts⟩ := isotropy_parts_rational hok hbd Y hYiso
  have hβex : ∀ α ∈ S, ∃ β : Fin s → D.boundaryNormalization, ∀ j, (cY α j : Ω) = ∑ t, r0 (β t) * r0 (cc t j) :=
    fun α hα => rational_isotropy_eq_combination hok hcont hbd hnb X' hii θ hθT hθr cc hccO hccE _ (fun j => (cY α j).2)
      (hparts α hα)
  choose! β hβ using hβex
  let C : Fin s → Ω := fun t => ∑ α ∈ S, Module.Basis.ofVectorSpace D.residueField Ω α * r0 (β α t)
  have hYC : ∀ j, Y j = ∑ t, C t * r0 (cc t j) := by
    intro j
    rw [hYdec j]
    simp only [C, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [hβ α hα j, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by ring

  have hwex : ∀ t i, ∃ w : D.boundaryNormalization, X' t (nb i) = w * nb i := fun t i => by
    have := (Submodule.mem_inf.1 (hii.1 t).1).1 i
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 this
    exact ⟨w, hw.symm⟩
  choose w hw using hwex
  have hgex : ∀ t l, ∃ g : Fin D.numBoundary ⊕ Fin ch.complementLength → D.boundaryNormalization, ∑ q, g q • u q = X' t (lb l) := fun t l =>
    (Submodule.mem_span_range_iff_exists_fun _).1
      (show X' t (lb l) ∈ Ideal.span (Set.range u) by rw [hspan']; exact (hii.1 t).2 _)
  choose g hg using hgex
  let N : Fin s → Matrix (Fin D.numBoundary ⊕ Fin ch.complementLength) (Fin D.numBoundary ⊕ Fin ch.complementLength) D.boundaryNormalization := fun t =>
    Matrix.of fun q q' => Sum.elim (fun i => if q' = Sum.inl i then w t i else 0) (fun l => g t l q') q
  have hN : ∀ t q, X' t (u q) = ∑ q', N t q q' * u q' := by
    intro t q
    rcases q with i | l
    · simp only [N, Matrix.of_apply, Sum.elim_inl, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        if_true]
      exact hw t i
    · show X' t (lb l) = _
      simp only [N, Matrix.of_apply, Sum.elim_inr]
      rw [← hg t l]
      simp [smul_eq_mul]

  let φ := TerminalCase.residueRingHom hV
  have hφ : ∀ x ∈ maximalIdeal D.boundaryNormalization, φ x = 0 := fun x hx => by
    by_contra h; exact (mem_maximalIdeal x).1 hx (TerminalCase.isUnit_of_residueRingHom_ne_zero hV h)
  have hφr : ∀ x : D.boundaryNormalization, φ x = r0 (x : E) := fun x => rfl
  have hconj := matrix_conj_map_residue φ hφ P P' h1 (fun t => Matrix.of (a t)) N (fun t => h3 t (N t) (hN t)) C
  have hP'P : P'.map φ * P.map φ = 1 := by
    rw [← Matrix.map_mul, matrix_map_eq_of_sub_mem_maximalIdeal φ hφ _ _ h2, Matrix.map_one _ (map_zero _) (map_one _)]

  have hwr : ∀ t i, r0 (w t i : E) = ∑ j, r0 (cc t j) * bd.boundaryCoefficients j i := by
    intro t i
    refine boundaryRow_residue hV hbd.isBoundaryCoefficients (θ t) (cc t) (hccO t) (hccE t) i (w t i) (w t i).2 ?_
    have := congrArg Subtype.val (hw t i)
    rw [← hθr t, restrictDerivationOsharp_apply, Subalgebra.coe_mul, hnb i] at this
    exact this
  have hgr : ∀ t l l', r0 (g t l (Sum.inr l') : E) = ∑ j, r0 (cc t j) * bd.secondConnectionMatrix j l l' := by
    intro t l l'
    refine complementBlock_residue hok hbd.isSecondConnection (θ t) (cc t) (hccO t) (hccE t) l (fun i => g t l (Sum.inl i))
      (fun l' => g t l (Sum.inr l')) (fun i => (g t l _).2) (fun l' => (g t l _).2) ?_ l'
    have := congrArg Subtype.val (hg t l)
    rw [← hθr t, restrictDerivationOsharp_apply, hlb l] at this
    rw [← this]
    simp only [u, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, Subalgebra.coe_add,
      Subalgebra.coe_mul]
    push_cast
    simp only [hnb, hlb]
  set M := ∑ t, C t • (N t).map φ with hMdef
  have hMapp : ∀ q q', M q q' = ∑ t, C t * φ (N t q q') := by
    intro q q'
    rw [hMdef, Matrix.sum_apply]
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  have hMnil : IsNilpotent M := by
    refine isNilpotent_block_of_zero_top M (fun i x => ?_) ?_
    · rw [hMapp]
      by_cases hx : x = Sum.inl i
      · subst hx
        simp only [N, Matrix.of_apply, Sum.elim_inl, if_true, hφr, hwr]
        have h0 := hYiso.2 i
        simp only [AlgebroidData.boundaryCoeffApply] at h0
        rw [← h0]
        simp only [hYC, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => by ring
      · simp only [N, Matrix.of_apply, Sum.elim_inl, if_neg hx, map_zero, mul_zero, Finset.sum_const_zero]
    · have hB : (Matrix.of fun l l' : Fin ch.complementLength => M (Sum.inr l) (Sum.inr l')) = bd.secondNormalModule.connMatrixAt Y := by
        ext l l'
        rw [Matrix.of_apply, hMapp]
        simp only [N, Matrix.of_apply, Sum.elim_inr, hφr, hgr]
        simp only [AlgebroidModule.connMatrixAt, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hYC, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => by ring
      rw [hB]; exact hYnil
  have hAnil : IsNilpotent (∑ t, C t • (Matrix.of (a t)).map φ) := by
    rw [hconj]; exact isNilpotent_conj _ _ hP'P M hMnil

  haveI hlh : IsLocalHom φ := ⟨fun x hx => TerminalCase.isUnit_of_residueRingHom_ne_zero hV hx.ne_zero⟩
  letI : Algebra (ResidueField D.boundaryNormalization) Ω := (ResidueField.lift φ).toAlgebra
  have hyp : ∀ c' : Fin s → AlgebraicClosure (ResidueField D.boundaryNormalization),
      IsNilpotent (∑ i, c' i • (Matrix.of fun i' l => residue D.boundaryNormalization (a i i' l)).map
        (algebraMap (ResidueField D.boundaryNormalization) (AlgebraicClosure (ResidueField D.boundaryNormalization)))) → c' = 0 := by
    intro c' hc'
    by_contra hne
    exact hSG c' hne hc'
  have hnil' : IsNilpotent (∑ i, C i • (Matrix.of fun i' l => residue D.boundaryNormalization (a i i' l)).map
      (algebraMap (ResidueField D.boundaryNormalization) Ω)) := by
    have e : ∀ i, (Matrix.of fun i' l => residue D.boundaryNormalization (a i i' l)).map (algebraMap (ResidueField D.boundaryNormalization) Ω) =
        (Matrix.of (a i)).map φ := by
      intro i; ext i' l
      simp only [Matrix.map_apply, Matrix.of_apply]
      rw [RingHom.algebraMap_toAlgebra, ResidueField.lift_residue_apply]
    simp only [e]; exact hAnil
  have hC0 := LieAndTame.noNilpotentCombinationOfAlgClosed.{u, u, u} (ResidueField D.boundaryNormalization) (AlgebraicClosure (ResidueField D.boundaryNormalization))
    s c (fun i => Matrix.of fun i' l => residue D.boundaryNormalization (a i i' l)) hyp Ω C hnil'
  funext j
  rw [hYC j, hC0]
  simp

end Foliation.AllRanks.Local.LieAlgebroid
