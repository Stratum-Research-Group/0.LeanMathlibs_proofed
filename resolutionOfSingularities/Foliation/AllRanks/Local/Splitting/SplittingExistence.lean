import Foliation.AllRanks.Local.Splitting.RiccatiScaling

universe u

namespace Foliation.AllRanks.Local.Splitting

open Splitting
open Curves.Local.Derivations Curves.Local.ThickTowers DenseTowers SplittingOperator Statement Matrix Polynomial

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isInMaximalIdealVector_vecMul_isSmallMatrix {m n : Type} [Fintype m] {r : m → Ω} {V : Matrix m n Ω} (hr : IsIntegralVector r) (hV : IsSmallMatrix V) :
    IsInMaximalIdealVector (r ᵥ* V) := fun j => by
  simp only [Matrix.vecMul, dotProduct]
  refine norm_sum_lt_one_of_forall_lt_one _ _ fun x _ => ?_
  rw [norm_mul]
  calc ‖r x‖ * ‖V x j‖ ≤ 1 * ‖V x j‖ := mul_le_mul_of_nonneg_right (hr x) (norm_nonneg _)
    _ < 1 := by rw [_root_.one_mul]; exact hV x j

theorem mem_span_rows_iff_vecMul {d q : ℕ} (f : Matrix (Fin d) (Fin q) Ω) (w : Fin q → Ω) :
    w ∈ Submodule.span Ω (Set.range f) ↔ ∃ c : Fin d → Ω, w = c ᵥ* f := by
  show w ∈ Submodule.span Ω (Set.range (fun i => f i)) ↔ _
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩; exact ⟨c, by rw [Matrix.vecMul_eq_sum, hc]⟩
  · rintro ⟨c, rfl⟩; exact ⟨c, by rw [Matrix.vecMul_eq_sum]⟩

theorem isSmallMatrix_fromBlocks_sub_one {d₁ d₂ : ℕ} (Cs : Matrix (Fin d₁) (Fin d₂) Ω) (C : Matrix (Fin d₂) (Fin d₁) Ω)
    (hCs : IsSmallMatrix Cs) (hC : IsSmallMatrix C) : IsSmallMatrix (Matrix.fromBlocks 1 Cs C 1 - 1) := by
  rintro (i | i) (j | j)
  · simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₁₁, Matrix.one_apply, Sum.inl.injEq]
    split_ifs <;> simp
  · simpa [Matrix.sub_apply] using hCs i j
  · simpa [Matrix.sub_apply] using hC i j
  · simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Sum.inr.injEq]
    split_ifs <;> simp

theorem exists_residueSplitting_latticeCoords {K : IntermediateField k Ω} {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) (h6 : LatticeInterSubspaceSummand Ω)
    {D : Derivation k Ω Ω} {s : ℝ} (hlev : IsAdmissibleLevel F D s) {q : ℕ} (G : Matrix (Fin q) (Fin q) Ω)
    (hInt : IsIntegralMatrix (F.valuePow (-s) • G)) (P₁ P₂ : Polynomial Ω) (hip1 : IsIntegralPoly P₁) (hip2 : IsIntegralPoly P₂)
    (hcop : IsCoprimeResidue P₁ P₂) (hcong : PolyResidueEq (F.valuePow (-s) • G).charpoly (P₁ * P₂)) :
    ∃ M₁ M₂ : Submodule Ω (Fin q → Ω), IsResidueSplitting F D G 1 s P₁ P₂ M₁ M₂ := by
  classical
  have : CompleteSpace Ω := hStd.1.2.2.completeSpace
  set A := F.valuePow (-s) • G with hAdef
  have hx : F.valuePow (-s) ≠ 0 := hStd.2.valuePow_ne_zero (-s) (Submodule.neg_mem _ hlev.2.1)
  obtain ⟨Pi, a, b, hPi, hPP, hAPi, ha, hb, hK1, hK2, hK3, hK4⟩ := exists_idempotent_of_isCoprimeResidue A hInt P₁ P₂ hip1 hip2 hcop hcong
  obtain ⟨d₁, d₂, E₁, E₂, Rinv, hE1, hE2, hRi, hRinvi, hRR, hRR'⟩ := exists_latticeBasis_adapted_idempotent h6 Pi hPi hPP
  set R := Matrix.fromRows E₁ E₂ with hRdef
  set GR := gaugeTransform D G R Rinv with hGR
  obtain ⟨hARi, hb12, hb21, hSy, hSy', -⟩ := blocks_scaledConnMatrix_adapted hStd hlev G hInt Pi hAPi E₁ E₂ Rinv hE1 hE2 hRi hRinvi hRR hRR'
    P₁ P₂ hip1 hip2 hcop hK1 hK2
  obtain ⟨C, ⟨hCs, hCeq⟩, -⟩ := riccati_existsUnique_small K F hStd D s hlev d₁ d₂ _ _ _ _ (fun a b => hARi _ _)
    (fun a b => hARi _ _) hb12 hb21 hSy
  obtain ⟨Cs, ⟨hCss, hCseq⟩, -⟩ := riccati_existsUnique_small K F hStd D s hlev d₂ d₁ _ _ _ _ (fun a b => hARi _ _)
    (fun a b => hARi _ _) hb21 hb12 hSy'
  have hC2 := (riccati_unscale D _ hx GR C).1 hCeq
  have hC1 := (riccati_unscale₁ D _ hx GR Cs).1 hCseq
  set f₁ := upperGraphRows Cs * R with hf₁
  set f₂ := lowerGraphRows C * R with hf₂
  have hst₂ : IsNablaStable D G (Submodule.span Ω (Set.range f₂)) :=
    (span_rows_stable_iff_exists D G R Rinv hRR hRR' (lowerGraphRows C)).2 ((riccati_iff_lowerGraphRows_stable D GR C).2 hC2)
  have hst₁ : IsNablaStable D G (Submodule.span Ω (Set.range f₁)) :=
    (span_rows_stable_iff_exists D G R Rinv hRR hRR' (upperGraphRows Cs)).2 ((riccati_iff_upperGraphRows_stable D GR Cs).2 hC1)
  set T := Matrix.fromBlocks (1 : Matrix (Fin d₁) (Fin d₁) Ω) Cs C 1 with hT
  have hT1 : IsSmallMatrix (T - 1) := isSmallMatrix_fromBlocks_sub_one Cs C hCss hCs
  have hTi : IsIntegralMatrix T := by
    have := isIntegralMatrix_add isIntegralMatrix_one (isIntegralMatrix_of_isSmallMatrix hT1); rwa [add_sub_cancel] at this
  obtain ⟨hTu, hTinv⟩ := isUnit_det_and_isIntegralMatrix_inv_of_isSmallMatrix_sub_one hTi hT1
  have hF : Matrix.fromRows f₁ f₂ = T * R := by rw [hf₁, hf₂, ← Matrix.fromRows_mul, fromRows_upperGraphRows_lowerGraphRows]
  set Fi := Rinv * T⁻¹ with hFi
  have hF1 : Matrix.fromRows f₁ f₂ * Fi = 1 := by
    rw [hF, hFi, Matrix.mul_assoc, ← Matrix.mul_assoc R, hRR', Matrix.one_mul, Matrix.mul_nonsing_inv _ hTu]
  have hF2 : Fi * Matrix.fromRows f₁ f₂ = 1 := by
    rw [hF, hFi, Matrix.mul_assoc, ← Matrix.mul_assoc T⁻¹, Matrix.nonsing_inv_mul _ hTu, Matrix.one_mul, hRR]
  have hFii : IsIntegralMatrix Fi := isIntegralMatrix_mul' hRinvi hTinv
  have hf1i : IsIntegralMatrix f₁ := isIntegralMatrix_mul' (by rw [upperGraphRows]; rintro i (j | j) <;> [exact isIntegralMatrix_one i j; exact isIntegralMatrix_of_isSmallMatrix hCss i j]) hRi
  have hf2i : IsIntegralMatrix f₂ := isIntegralMatrix_mul' (by rw [lowerGraphRows]; rintro i (j | j) <;> [exact isIntegralMatrix_of_isSmallMatrix hCs i j; exact isIntegralMatrix_one i j]) hRi
  have hsplitF : ∀ c : Fin d₁ ⊕ Fin d₂ → Ω, c ᵥ* Matrix.fromRows f₁ f₂ =
      (fun i => c (Sum.inl i)) ᵥ* f₁ + (fun i => c (Sum.inr i)) ᵥ* f₂ := fun c => vecMul_fromRows f₁ f₂ c
  have hrowsplit : ∀ v : Fin q → Ω, v = (fun i => (v ᵥ* Rinv) (Sum.inl i)) ᵥ* E₁ +
      (fun i => (v ᵥ* Rinv) (Sum.inr i)) ᵥ* E₂ := fun v => by
    rw [← vecMul_fromRows, Matrix.vecMul_vecMul, hRR, Matrix.vecMul_one]
  have hcz := coords_eq_zero_of_adapted Pi E₁ E₂ Rinv hE1 hE2 hRR hRR'
  have hE1i : IsIntegralMatrix E₁ := fun i j => hRi (Sum.inl i) j
  have hE2i : IsIntegralMatrix E₂ := fun i j => hRi (Sum.inr i) j
  have hE1P : E₁ * Pi = E₁ := by ext a j; exact congrFun (hE1 a) j
  have hE2P : E₂ * (1 - Pi) = E₂ := by
    have h0 : E₂ * Pi = 0 := by ext b j; exact congrFun (hE2 b) j
    rw [Matrix.mul_sub, Matrix.mul_one, h0, sub_zero]
  have hf1 : f₁ = E₁ + Cs * E₂ := upperGraphRows_mul Cs E₁ E₂
  have hf2 : f₂ = C * E₁ + E₂ := lowerGraphRows_mul C E₁ E₂

  have hcoord₁ : ∀ d : Fin d₁ → Ω, IsIntegralVector (d ᵥ* f₁) → IsIntegralVector d := fun d hd i => by
    have e : (d ᵥ* f₁) ᵥ* Fi = Sum.elim d (0 : Fin d₂ → Ω) := by
      have : d ᵥ* f₁ = Sum.elim d (0 : Fin d₂ → Ω) ᵥ* Matrix.fromRows f₁ f₂ := by
        rw [hsplitF]; change d ᵥ* f₁ = d ᵥ* f₁ + (0 : Fin d₂ → Ω) ᵥ* f₂; rw [Matrix.zero_vecMul, add_zero]
      rw [this, Matrix.vecMul_vecMul, hF1, Matrix.vecMul_one]
    have := isIntegralVector_vecMul_isIntegralMatrix hd hFii (Sum.inl i)
    rwa [e] at this
  have hcoord₂ : ∀ d : Fin d₂ → Ω, IsIntegralVector (d ᵥ* f₂) → IsIntegralVector d := fun d hd i => by
    have e : (d ᵥ* f₂) ᵥ* Fi = Sum.elim (0 : Fin d₁ → Ω) d := by
      have : d ᵥ* f₂ = Sum.elim (0 : Fin d₁ → Ω) d ᵥ* Matrix.fromRows f₁ f₂ := by
        rw [hsplitF]; change d ᵥ* f₂ = (0 : Fin d₁ → Ω) ᵥ* f₁ + d ᵥ* f₂; rw [Matrix.zero_vecMul, zero_add]
      rw [this, Matrix.vecMul_vecMul, hF1, Matrix.vecMul_one]
    have := isIntegralVector_vecMul_isIntegralMatrix hd hFii (Sum.inr i)
    rwa [e] at this
  refine ⟨Submodule.span Ω (Set.range f₁), Submodule.span Ω (Set.range f₂), ?_, hst₁, hst₂, ?_, ?_⟩
  · refine ⟨Submodule.disjoint_def.2 fun w h1 h2 => ?_, ?_⟩
    · obtain ⟨c₁, rfl⟩ := (mem_span_rows_iff_vecMul f₁ w).1 h1
      obtain ⟨c₂, hc₂⟩ := (mem_span_rows_iff_vecMul f₂ _).1 h2
      have h0 : Sum.elim c₁ (-c₂) ᵥ* Matrix.fromRows f₁ f₂ = 0 := by
        rw [hsplitF]; simp only [Sum.elim_inl, Sum.elim_inr]
        rw [Matrix.neg_vecMul, hc₂]; simp
      have := congrArg (· ᵥ* Fi) h0
      simp only [Matrix.vecMul_vecMul, hF1, Matrix.vecMul_one, Matrix.zero_vecMul] at this
      have hc1 : c₁ = 0 := _root_.funext fun i => congrFun this (Sum.inl i)
      rw [hc1, Matrix.zero_vecMul]
    · rw [codisjoint_iff, eq_top_iff]
      intro w _
      have e : w = (w ᵥ* Fi) ᵥ* Matrix.fromRows f₁ f₂ := by rw [Matrix.vecMul_vecMul, hF2, Matrix.vecMul_one]
      rw [e, hsplitF]
      exact Submodule.add_mem_sup (vecMul_mem_span_rows f₁ _) (vecMul_mem_span_rows f₂ _)
  · intro w hw
    have hwi : IsIntegralVector w := (memRowLattice_one w).1 hw
    have hci : IsIntegralVector (w ᵥ* Fi) := isIntegralVector_vecMul_isIntegralMatrix hwi hFii
    refine ⟨_, vecMul_mem_span_rows f₁ (fun i => (w ᵥ* Fi) (Sum.inl i)), _, vecMul_mem_span_rows f₂ (fun i => (w ᵥ* Fi) (Sum.inr i)),
      (memRowLattice_one _).2 (isIntegralVector_vecMul_isIntegralMatrix (fun i => hci _) hf1i), (memRowLattice_one _).2 (isIntegralVector_vecMul_isIntegralMatrix (fun i => hci _) hf2i), ?_⟩
    rw [← hsplitF, Matrix.vecMul_vecMul, hF2, Matrix.vecMul_one]
  · intro Mi Pi' h
    simp only [inv_one, Matrix.vecMul_one, gauge_one']
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      refine ⟨fun w hw hlat => ?_, fun c hc hsm => ?_⟩
      · obtain ⟨d, rfl⟩ := (mem_span_rows_iff_vecMul f₁ w).1 hw
        have hd := hcoord₁ d ((memRowLattice_one _).1 hlat)
        rw [Matrix.vecMul_vecMul]
        refine isInMaximalIdealVector_vecMul_isSmallMatrix hd ?_
        rw [hf1, Matrix.add_mul, ← hE1P, Matrix.mul_assoc E₁ Pi, Matrix.mul_assoc Cs]
        exact isSmallMatrix_add (isIntegralMatrix_mul_isSmallMatrix hE1i hK1)
          (isSmallMatrix_mul_isIntegralMatrix hCss (isIntegralMatrix_mul' hE2i (isIntegralMatrix_aeval hInt P₁ hip1)))
      · have hsmall1 : IsInMaximalIdealVector (c ᵥ* (1 - Pi)) := by
          have e : (1 : Matrix (Fin q) (Fin q) Ω) - Pi = aeval A P₁ * aeval A a +
              ((1 - Pi) - aeval A P₁ * aeval A a) := by abel
          rw [e, Matrix.vecMul_add, ← Matrix.vecMul_vecMul]
          intro j
          exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
            (max_lt (isInMaximalIdealVector_vecMul_isIntegralMatrix hsm (isIntegralMatrix_aeval hInt a ha) j) (isInMaximalIdealVector_vecMul_isSmallMatrix hc hK3 j))
        set v := c ᵥ* Pi with hv
        have hvPi : v ᵥ* Pi = v := by rw [hv, Matrix.vecMul_vecMul, hPP]
        have hvi : IsIntegralVector v := isIntegralVector_vecMul_isIntegralMatrix hc hPi
        have he : IsIntegralVector (v ᵥ* Rinv) := isIntegralVector_vecMul_isIntegralMatrix hvi hRinvi
        have hv2 : (fun i => (v ᵥ* Rinv) (Sum.inr i)) = 0 := _root_.funext ((hcz v).1 hvPi)
        have hvE : v = (fun i => (v ᵥ* Rinv) (Sum.inl i)) ᵥ* E₁ := by
          conv_lhs => rw [hrowsplit v]
          rw [hv2, Matrix.zero_vecMul, add_zero]
        refine ⟨(fun i => (v ᵥ* Rinv) (Sum.inl i)) ᵥ* f₁, vecMul_mem_span_rows f₁ _,
          (memRowLattice_one _).2 (isIntegralVector_vecMul_isIntegralMatrix (fun i => he _) hf1i), ?_⟩
        have e : (fun i => (v ᵥ* Rinv) (Sum.inl i)) ᵥ* f₁ - c =
            ((fun i => (v ᵥ* Rinv) (Sum.inl i)) ᵥ* (Cs * E₂)) - c ᵥ* (1 - Pi) := by
          rw [hf1, Matrix.vecMul_add, ← hvE, hv, Matrix.vecMul_sub, Matrix.vecMul_one]; abel
        rw [e]
        intro j
        exact lt_of_le_of_lt (norm_sub_le_max' _ _)
          (max_lt (isInMaximalIdealVector_vecMul_isSmallMatrix (fun i => he _) (isSmallMatrix_mul_isIntegralMatrix hCss hE2i) j) (hsmall1 j))
    · rw [h1, h2]
      refine ⟨fun w hw hlat => ?_, fun c hc hsm => ?_⟩
      · obtain ⟨d, rfl⟩ := (mem_span_rows_iff_vecMul f₂ w).1 hw
        have hd := hcoord₂ d ((memRowLattice_one _).1 hlat)
        rw [Matrix.vecMul_vecMul]
        refine isInMaximalIdealVector_vecMul_isSmallMatrix hd ?_
        rw [hf2, Matrix.add_mul, ← hE2P, Matrix.mul_assoc E₂ (1 - Pi), Matrix.mul_assoc C]
        exact isSmallMatrix_add (isSmallMatrix_mul_isIntegralMatrix hCs (isIntegralMatrix_mul' hE1i (isIntegralMatrix_aeval hInt P₂ hip2)))
          (isIntegralMatrix_mul_isSmallMatrix hE2i hK2)
      · have hsmallP : IsInMaximalIdealVector (c ᵥ* Pi) := by
          have e : Pi = aeval A P₂ * aeval A b + (Pi - aeval A P₂ * aeval A b) := by abel
          rw [e, Matrix.vecMul_add, ← Matrix.vecMul_vecMul]
          intro j
          exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
            (max_lt (isInMaximalIdealVector_vecMul_isIntegralMatrix hsm (isIntegralMatrix_aeval hInt b hb) j) (isInMaximalIdealVector_vecMul_isSmallMatrix hc hK4 j))
        set v := c ᵥ* (1 - Pi) with hv
        have hvPi : v ᵥ* Pi = 0 := by
          rw [hv, Matrix.vecMul_vecMul, Matrix.sub_mul, hPP, Matrix.one_mul, sub_self, Matrix.vecMul_zero]
        have hvi : IsIntegralVector v := isIntegralVector_vecMul_isIntegralMatrix hc (fun i j => by
          rw [Matrix.sub_apply]
          refine le_trans (norm_sub_le_max' _ _) (max_le ?_ (hPi i j))
          rw [Matrix.one_apply]; split_ifs <;> simp)
        have he : IsIntegralVector (v ᵥ* Rinv) := isIntegralVector_vecMul_isIntegralMatrix hvi hRinvi
        have hv1 : (fun i => (v ᵥ* Rinv) (Sum.inl i)) = 0 := _root_.funext ((hcz v).2 hvPi)
        have hvE : v = (fun i => (v ᵥ* Rinv) (Sum.inr i)) ᵥ* E₂ := by
          conv_lhs => rw [hrowsplit v]
          rw [hv1, Matrix.zero_vecMul, zero_add]
        refine ⟨(fun i => (v ᵥ* Rinv) (Sum.inr i)) ᵥ* f₂, vecMul_mem_span_rows f₂ _,
          (memRowLattice_one _).2 (isIntegralVector_vecMul_isIntegralMatrix (fun i => he _) hf2i), ?_⟩
        have e : (fun i => (v ᵥ* Rinv) (Sum.inr i)) ᵥ* f₂ - c =
            ((fun i => (v ᵥ* Rinv) (Sum.inr i)) ᵥ* (C * E₁)) - c ᵥ* Pi := by
          rw [hf2, Matrix.vecMul_add, ← hvE, hv, Matrix.vecMul_sub, Matrix.vecMul_one]; abel
        rw [e]
        intro j
        exact lt_of_le_of_lt (norm_sub_le_max' _ _)
          (max_lt (isInMaximalIdealVector_vecMul_isSmallMatrix (fun i => he _) (isSmallMatrix_mul_isIntegralMatrix hCs hE1i) j) (hsmallP j))

end Foliation.AllRanks.Local.Splitting
