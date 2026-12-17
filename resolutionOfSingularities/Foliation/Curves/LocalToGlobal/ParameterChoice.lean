import Foliation.Curves.LocalToGlobal.StandardSettingBlocks

universe u

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing Local.Derivations LocalToGlobal

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [Field E] [Algebra k E]

abbrev updateParameters (S : StrictHenselianSetting k Ω E) (n' : Fin S.dim → E) (ps bl : Fin S.dim → ℕ) (al : Fin S.dim → Ω) : StrictHenselianSetting k Ω E :=
  { S with regularParams := n', blockPosition := ps, block := bl, connectionCoeff := al }

def IsParameterChoice (S : StrictHenselianSetting k Ω E) [IsLocalRing S.kummerNormalization] {Ξ : Type u} (𝒜 : Ξ → AddSubgroup S.kummerNormalization) (n' : Fin S.dim → E)
    (ps bl : Fin S.dim → ℕ) (al : Fin S.dim → Ω) : Prop :=
  let S' := updateParameters S n' ps bl al
  (∀ i : Fin S.dim, (i : ℕ) < S.numRoots → n' i = S.regularParams i) ∧
  (∀ l, n' l ∈ S.kummerNormalization) ∧
  (∀ l, ∃ (χ : Ξ) (h : n' l ∈ S.kummerNormalization), (⟨n' l, h⟩ : S.kummerNormalization) ∈ 𝒜 χ) ∧
  Ideal.span {x : S.kummerNormalization | ∃ i, (x : E) = n' i} = maximalIdeal S.kummerNormalization ∧
  (∀ i : Fin S.dim, (i : ℕ) < S.numRoots → ps i = 0) ∧
  (¬ S'.ExistsNonzeroParamResidue → ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → S'.blockPosition l < S'.blockLength l ∧
    ∀ l' : Fin S.dim, S.numRoots ≤ (l' : ℕ) → S'.block l = S'.block l' → S'.blockPosition l = S'.blockPosition l' → l = l') ∧
  (∀ l, S'.connectionCoeff l ∈ S.residueField) ∧
  (¬ S'.ExistsNonzeroParamResidue → ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → ∃ b : Fin S.dim → E,
    (∀ l', b l' ∈ S.kummerNormalization ∧ S.residueEval (b l') = S'.connectionMatrix l l') ∧
    ∃ (g : Fin S.dim → E) (h : Fin S.dim → Fin S.dim → E), (∀ i, g i ∈ S.kummerNormalization) ∧ (∀ i j, h i j ∈ S.kummerNormalization) ∧
      S'.derivParam l = (∑ l' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) then b l' * S'.regularParams l' else 0) +
        (∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then S'.regularParams i * g i else 0) + ∑ i, ∑ j, S'.regularParams i * S'.regularParams j * h i j) ∧
  (S'.ExistsNonzeroParamResidue → ∀ l, S'.blockPosition l = 0) ∧
  (¬ S'.ExistsNonzeroParamResidue → (∀ h ∈ S.kummerNormalization, S.residueEval (S'.normalizedDerivation h) = 0) → S'.minSlope ≠ ⊤)

theorem normalizedDerivation_updateParameters (S : StrictHenselianSetting k Ω E) (hc0 : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.divisorExponent l = 0)
    (n' : Fin S.dim → E) (hn' : ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → n' i = S.regularParams i) (ps bl : Fin S.dim → ℕ)
    (al : Fin S.dim → Ω) : (updateParameters S n' ps bl al).normalizedDerivation = S.normalizedDerivation := by
  unfold StrictHenselianSetting.normalizedDerivation
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  show n' i ^ (-S.divisorExponent i) = S.regularParams i ^ (-S.divisorExponent i)
  by_cases h : (i : ℕ) < S.numRoots
  · rw [hn' i h]
  · rw [hc0 i (by omega), neg_zero, zpow_zero, zpow_zero]

theorem card_fin_ge_eq_sub (e r : ℕ) : Fintype.card {l : Fin e // r ≤ (l : ℕ)} = e - r := by
  let eqv : {l : Fin e // r ≤ (l : ℕ)} ≃ Fin (e - r) :=
    { toFun := fun l => ⟨(l : ℕ) - r, by have := l.1.2; omega⟩
      invFun := fun j => ⟨⟨(j : ℕ) + r, by have := j.2; omega⟩, by simp⟩
      left_inv := fun l => Subtype.ext (Fin.ext (by simp; have := l.2; omega))
      right_inv := fun j => Fin.ext (by simp) }
  rw [Fintype.card_congr eqv, Fintype.card_fin]

theorem exists_isParameterChoice_of_blockBasis (S : StrictHenselianSetting k Ω E) [IsLocalRing S.kummerNormalization] {Ξ : Type u} [AddCommGroup Ξ] [DecidableEq Ξ]
    (𝒜 : Ξ → AddSubgroup S.kummerNormalization) [GradedRing 𝒜]
    (hc0 : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.divisorExponent l = 0)
    (hδ : ∀ x ∈ S.kummerNormalization, S.normalizedDerivation x ∈ S.kummerNormalization)
    (hδm : ∀ x ∈ maximalIdeal S.kummerNormalization, restrictDerivationToSubalgebra S.kummerNormalization S.normalizedDerivation hδ x ∈ maximalIdeal S.kummerNormalization)
    (hr : S.numRoots ≤ S.dim) (u : Fin S.numRoots → S.kummerNormalization) (hu_eq : ∀ i, (u i : E) = S.regularParams (Fin.castLE hr i))
    (χu : Fin S.numRoots → Ξ) (hu𝒜 : ∀ i, u i ∈ 𝒜 (χu i)) (hu : ∀ i, u i ∈ maximalIdeal S.kummerNormalization)
    (a : Fin S.numRoots → S.kummerNormalization) (hlogA : ∀ i, restrictDerivationToSubalgebra S.kummerNormalization S.normalizedDerivation hδ (u i) = a i * u i)
    (hres : ∀ x : S.kummerNormalization, x ∈ maximalIdeal S.kummerNormalization ↔ S.residueEval x = 0)
    (hev_add : ∀ a ∈ S.kummerNormalization, ∀ b ∈ S.kummerNormalization, S.residueEval (a + b) = S.residueEval a + S.residueEval b)
    (hev_one : S.residueEval 1 = 1) (hevKT : ∀ h ∈ S.kummerNormalization, S.residueEval h ∈ S.residueField)
    (hn0 : ∀ i : Fin S.numRoots, S.regularParams (Fin.castLE hr i) ≠ 0)
    (hfin : Module.finrank (ResidueField S.kummerNormalization) (CotangentQuotient u hu) = S.dim - S.numRoots)
    {t : ℕ} (χ : Fin t → Ξ) (ξ : Ξ) (v : Fin t → CotangentQuotient u hu) (q : Fin t → ℕ)
    (α : ∀ j, Fin (q j) → ResidueField S.kummerNormalization)
    (hB : IsHomogeneousBlockBasis (cotangentQuotientGradedPiece 𝒜 u hu) ξ
      (cotangentQuotientConnection (restrictDerivationToSubalgebra S.kummerNormalization S.normalizedDerivation hδ) hδm u hu (fun i => ⟨a i, hlogA i⟩)) t χ v q α)
    (hL : HasHomogeneousBasisLifts 𝒜 u hu (fun p : Σ j, Fin (q j) => χ p.1 + (p.2 : ℕ) • ξ)
      (fun p => (⇑(cotangentQuotientConnection (restrictDerivationToSubalgebra S.kummerNormalization S.normalizedDerivation hδ) hδm u hu (fun i => ⟨a i, hlogA i⟩)))^[p.2] (v p.1)))
    (hB0 : residueDerivation (restrictDerivationToSubalgebra S.kummerNormalization S.normalizedDerivation hδ) hδm = 0 →
      (∃ i, residue S.kummerNormalization (a i) ≠ 0) ∨ ∃ j i, α j i ≠ 0) :
    ∃ (n' : Fin S.dim → E) (ps bl : Fin S.dim → ℕ) (al : Fin S.dim → Ω), IsParameterChoice S 𝒜 n' ps bl al := by
  classical
  obtain ⟨-, -, -, hrel, hli, hsp⟩ := hB
  obtain ⟨y, hy𝒜, hy, hyspan, -⟩ := hL
  have hcardS : Fintype.card (Σ j, Fin (q j)) = S.dim - S.numRoots := by
    rw [← hfin]; exact (Module.finrank_eq_card_basis (Module.Basis.mk hli (by rw [hsp]))).symm
  let σ : {l : Fin S.dim // S.numRoots ≤ (l : ℕ)} ≃ Σ j, Fin (q j) :=
    Fintype.equivOfCardEq (by rw [card_fin_ge_eq_sub, hcardS])
  let n' : Fin S.dim → E := fun l =>
    if h : (l : ℕ) < S.numRoots then S.regularParams l else ((y (σ ⟨l, not_lt.mp h⟩) : S.kummerNormalization) : E)
  let ps : Fin S.dim → ℕ := fun l => if h : (l : ℕ) < S.numRoots then 0 else ((σ ⟨l, not_lt.mp h⟩).2 : ℕ)
  let bl : Fin S.dim → ℕ := fun l => if h : (l : ℕ) < S.numRoots then 0 else ((σ ⟨l, not_lt.mp h⟩).1 : ℕ)
  let al : Fin S.dim → Ω := fun l =>
    if h : (l : ℕ) < S.numRoots then 0 else evOnResidueField S (α (σ ⟨l, not_lt.mp h⟩).1 (σ ⟨l, not_lt.mp h⟩).2)
  have hn'lt : ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → n' i = S.regularParams i := fun i h => dif_pos h
  have hn'ge : ∀ (l : Fin S.dim) (hl : S.numRoots ≤ (l : ℕ)), n' l = ((y (σ ⟨l, hl⟩) : S.kummerNormalization) : E) :=
    fun l hl => dif_neg (not_lt.mpr hl)
  have hps : ∀ (l : Fin S.dim) (hl : S.numRoots ≤ (l : ℕ)), ps l = (σ ⟨l, hl⟩).2 := fun l hl => dif_neg (not_lt.mpr hl)
  have hbl : ∀ (l : Fin S.dim) (hl : S.numRoots ≤ (l : ℕ)), bl l = (σ ⟨l, hl⟩).1 := fun l hl => dif_neg (not_lt.mpr hl)
  have hal : ∀ (l : Fin S.dim) (hl : S.numRoots ≤ (l : ℕ)), al l = evOnResidueField S (α (σ ⟨l, hl⟩).1 (σ ⟨l, hl⟩).2) :=
    fun l hl => dif_neg (not_lt.mpr hl)
  have hd := normalizedDerivation_updateParameters S hc0 n' hn'lt ps bl al
  have hcast : ∀ (l : Fin S.dim) (h : (l : ℕ) < S.numRoots), Fin.castLE hr ⟨l, h⟩ = l := fun l h => Fin.ext rfl
  have hroot : ∀ i : Fin S.numRoots, n' (Fin.castLE hr i) = (u i : E) := fun i => by
    rw [hn'lt _ i.2, hu_eq]
  have hmem' : ∀ l, n' l ∈ S.kummerNormalization := by
    intro l
    by_cases h : (l : ℕ) < S.numRoots
    · rw [hn'lt l h, ← hcast l h, ← hu_eq]; exact (u _).2
    · rw [hn'ge l (not_lt.mp h)]; exact (y _ : S.kummerNormalization).2
  have hnotA : ¬ (updateParameters S n' ps bl al).ExistsNonzeroParamResidue := by
    rintro ⟨l, hl, hE⟩
    apply hE
    show S.residueEval ((updateParameters S n' ps bl al).normalizedDerivation (n' l)) = 0
    rw [hd, hn'ge l hl]
    have := hδm _ (y (σ ⟨l, hl⟩)).2
    rw [hres, restrictDerivationToSubalgebra_apply] at this
    exact this
  refine ⟨n', ps, bl, al, hn'lt, hmem', ?_, ?_, fun i h => dif_pos h, fun _ => isStandard_blocks_of_sigmaEquiv (updateParameters S n' ps bl al) σ hps hbl,
    ?_, fun _ => ?_, fun hA => absurd hA hnotA, fun _ hev => ?_⟩
  · intro l
    by_cases h : (l : ℕ) < S.numRoots
    · refine ⟨χu ⟨l, h⟩, hmem' l, ?_⟩
      have : (⟨n' l, hmem' l⟩ : S.kummerNormalization) = u ⟨l, h⟩ := Subtype.ext (by
        show n' l = (u ⟨l, h⟩ : E); rw [hu_eq, hcast l h, hn'lt l h])
      rw [this]; exact hu𝒜 _
    · refine ⟨χ (σ ⟨l, not_lt.mp h⟩).1 + ((σ ⟨l, not_lt.mp h⟩).2 : ℕ) • ξ, hmem' l, ?_⟩
      have : (⟨n' l, hmem' l⟩ : S.kummerNormalization) = (y (σ ⟨l, not_lt.mp h⟩) : S.kummerNormalization) :=
        Subtype.ext (hn'ge l (not_lt.mp h))
      rw [this]; exact hy𝒜 _
  · rw [← hyspan]
    congr 1
    ext x
    constructor
    · rintro ⟨i, hi⟩
      by_cases h : (i : ℕ) < S.numRoots
      · left; exact ⟨⟨i, h⟩, Subtype.ext (by rw [hu_eq, hcast i h, hi, hn'lt i h])⟩
      · right; exact ⟨σ ⟨i, not_lt.mp h⟩, Subtype.ext (by rw [hi, hn'ge i (not_lt.mp h)])⟩
    · rintro (⟨j, rfl⟩ | ⟨p, rfl⟩)
      · exact ⟨Fin.castLE hr j, (hroot j).symm⟩
      · refine ⟨(σ.symm p).1, ?_⟩
        rw [hn'ge _ (σ.symm p).2]
        simp
  · intro l
    by_cases h : (l : ℕ) < S.numRoots
    · show al l ∈ S.residueField
      simp only [al, dif_pos h]; exact zero_mem _
    · show al l ∈ S.residueField
      rw [hal l (not_lt.mp h)]; exact hevKT _ (Function.surjInv _ _ : S.kummerNormalization).2
  · exact nablaLink_of_normalizedDerivation (S := updateParameters S n' ps bl al) S.normalizedDerivation hd hδ hδm hres hev_add hev_one hr
      (fun l => ⟨n' l, hmem' l⟩) (fun l => rfl) (by
        rw [← hyspan]
        congr 1
        ext x
        constructor
        · rintro ⟨i, rfl⟩
          by_cases h : (i : ℕ) < S.numRoots
          · left; exact ⟨⟨i, h⟩, Subtype.ext (by show _ = n' i; rw [hu_eq, hcast i h, hn'lt i h])⟩
          · right; exact ⟨σ ⟨i, not_lt.mp h⟩, Subtype.ext (by show _ = n' i; rw [hn'ge i (not_lt.mp h)])⟩
        · rintro (⟨j, rfl⟩ | ⟨p, rfl⟩)
          · exact ⟨Fin.castLE hr j, Subtype.ext (hroot j)⟩
          · refine ⟨(σ.symm p).1, Subtype.ext ?_⟩
            show n' _ = _
            rw [hn'ge _ (σ.symm p).2]
            simp)
      u (fun i => (hroot i).symm) hu (fun i => ⟨a i, hlogA i⟩) v q α hrel y hy σ hn'ge hps hbl hal
  · have hT : residueDerivation (restrictDerivationToSubalgebra S.kummerNormalization S.normalizedDerivation hδ) hδm = 0 := by
      rw [residueDerivation_eq_zero_iff_ev_normalizedDerivation_eq_zero S hδ hδm hres]
      intro h hh
      have := hev h hh
      rwa [hd] at this
    refine sStarB0_of_coeff_ne_zero (S := updateParameters S n' ps bl al) hres hev_add hr (fun i => by show n' _ ≠ 0; rw [hroot, hu_eq]; exact hn0 i) a
      (fun i => by
        show (updateParameters S n' ps bl al).normalizedDerivation (n' (Fin.castLE hr i)) = (a i : E) * n' (Fin.castLE hr i)
        rw [hd, hroot]
        have := congrArg (fun z : S.kummerNormalization => (z : E)) (hlogA i)
        simpa using this) q α σ hal (hB0 hT)

theorem exists_isParameterChoice (S : StrictHenselianSetting k Ω E) [IsLocalRing S.kummerNormalization] [IsNoetherianRing S.kummerNormalization]
    {Ξ : Type u} [AddCommGroup Ξ] [DecidableEq Ξ] [Fintype Ξ] (𝒜 : Ξ → AddSubgroup S.kummerNormalization) [GradedRing 𝒜]
    (hm : ∀ χ ≠ 0, ∀ x ∈ 𝒜 χ, x ∈ maximalIdeal S.kummerNormalization)
    (hc0 : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.divisorExponent l = 0)
    (hδ : ∀ x ∈ S.kummerNormalization, S.normalizedDerivation x ∈ S.kummerNormalization) (ξ : Ξ)
    (hξ : ∀ χ, ∀ x ∈ 𝒜 χ, restrictDerivationToSubalgebra S.kummerNormalization S.normalizedDerivation hδ x ∈ 𝒜 (χ + ξ))
    (hr : S.numRoots ≤ S.dim) (u : Fin S.numRoots → S.kummerNormalization) (hu_eq : ∀ i, (u i : E) = S.regularParams (Fin.castLE hr i))
    (χu : Fin S.numRoots → Ξ) (hu𝒜 : ∀ i, u i ∈ 𝒜 (χu i)) (hu : ∀ i, u i ∈ maximalIdeal S.kummerNormalization)
    (hli : LinearIndependent (ResidueField S.kummerNormalization)
      fun i => (maximalIdeal S.kummerNormalization).toCotangent ⟨u i, hu i⟩)
    (hdim : Module.finrank (ResidueField S.kummerNormalization) (CotangentSpace S.kummerNormalization) = S.dim)
    (a : Fin S.numRoots → S.kummerNormalization) (hlogA : ∀ i, restrictDerivationToSubalgebra S.kummerNormalization S.normalizedDerivation hδ (u i) = a i * u i)
    (hgood : Statement.RankOne.IsLogCanonical k (restrictDerivationToSubalgebra S.kummerNormalization S.normalizedDerivation hδ))
    (hres : ∀ x : S.kummerNormalization, x ∈ maximalIdeal S.kummerNormalization ↔ S.residueEval x = 0)
    (hev_add : ∀ a ∈ S.kummerNormalization, ∀ b ∈ S.kummerNormalization, S.residueEval (a + b) = S.residueEval a + S.residueEval b)
    (hev_one : S.residueEval 1 = 1) (hevKT : ∀ h ∈ S.kummerNormalization, S.residueEval h ∈ S.residueField)
    (hn0 : ∀ i : Fin S.numRoots, S.regularParams (Fin.castLE hr i) ≠ 0) :
    ∃ (n' : Fin S.dim → E) (ps bl : Fin S.dim → ℕ) (al : Fin S.dim → Ω), IsParameterChoice S 𝒜 n' ps bl al := by
  classical
  obtain ⟨t0, χ0, y0, hy0, hcard, hsp0, -⟩ := exists_homogeneous_regular_completion 𝒜 hm u hu (fun i => ⟨χu i, hu𝒜 i⟩) hli
  have ht0 : t0 = S.dim - S.numRoots := by omega
  let N0 : Fin S.dim → S.kummerNormalization := fun l =>
    if h : (l : ℕ) < S.numRoots then u ⟨l, h⟩ else (y0 ⟨(l : ℕ) - S.numRoots, by have := l.2; omega⟩ : S.kummerNormalization)
  let χn : Fin S.dim → Ξ := fun l =>
    if h : (l : ℕ) < S.numRoots then χu ⟨l, h⟩ else χ0 ⟨(l : ℕ) - S.numRoots, by have := l.2; omega⟩
  have hN0u : ∀ i, N0 (Fin.castLE hr i) = u i := fun i => by
    simp only [N0, dif_pos (show ((Fin.castLE hr i : Fin S.dim) : ℕ) < S.numRoots from i.2)]; rfl
  have hN0𝒜 : ∀ l, N0 l ∈ 𝒜 (χn l) := by
    intro l
    by_cases h : (l : ℕ) < S.numRoots
    · simp only [N0, χn, dif_pos h]; exact hu𝒜 _
    · simp only [N0, χn, dif_neg h]; exact hy0 _
  have hspanN0 : Ideal.span (Set.range N0) = maximalIdeal S.kummerNormalization := by
    rw [← hsp0]
    congr 1
    ext x
    constructor
    · rintro ⟨l, rfl⟩
      by_cases h : (l : ℕ) < S.numRoots
      · left; exact ⟨⟨l, h⟩, by simp only [N0, dif_pos h]⟩
      · right; exact ⟨⟨(l : ℕ) - S.numRoots, by have := l.2; omega⟩, by simp only [N0, dif_neg h]⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Fin.castLE hr i, hN0u i⟩
      · refine ⟨⟨(j : ℕ) + S.numRoots, by omega⟩, ?_⟩
        have h : ¬ ((j : ℕ) + S.numRoots < S.numRoots) := by omega
        simp only [N0, dif_neg h]
        congr 2
        ext; simp
  have hlogA0 : ∀ i, restrictDerivationToSubalgebra S.kummerNormalization S.normalizedDerivation hδ (N0 (Fin.castLE hr i)) = a i * N0 (Fin.castLE hr i) := by
    intro i; rw [hN0u]; exact hlogA i
  have R := localDerivation_cases 𝒜 hm (restrictDerivationToSubalgebra S.kummerNormalization S.normalizedDerivation hδ) ξ hξ hr N0 χn hN0𝒜 hspanN0 hdim a hlogA0 hgood
  have hu0 : ∀ i, N0 (Fin.castLE hr i) ∈ maximalIdeal S.kummerNormalization := fun i => by rw [hN0u]; exact hu i
  have hueq0 : ∀ i, ((N0 (Fin.castLE hr i) : S.kummerNormalization) : E) = S.regularParams (Fin.castLE hr i) := fun i => by
    rw [hN0u, hu_eq]
  have hu𝒜0 : ∀ i, N0 (Fin.castLE hr i) ∈ 𝒜 (χu i) := fun i => by rw [hN0u]; exact hu𝒜 i
  by_cases hδm : ∀ x ∈ maximalIdeal S.kummerNormalization, restrictDerivationToSubalgebra S.kummerNormalization S.normalizedDerivation hδ x ∈ maximalIdeal S.kummerNormalization
  · obtain ⟨hL7, hB0d, hB1d⟩ := R.2 hδm hu0
    have hfin := hL7.2.1
    by_cases hT : residueDerivation (restrictDerivationToSubalgebra S.kummerNormalization S.normalizedDerivation hδ) hδm = 0
    · obtain ⟨-, t, χ, v, q, α, hB, hne, hL⟩ := hB0d hT
      exact exists_isParameterChoice_of_blockBasis S 𝒜 hc0 hδ hδm hr (fun i => N0 (Fin.castLE hr i)) hueq0 χu hu𝒜0 hu0 a hlogA0
        hres hev_add hev_one hevKT hn0 hfin χ ξ v q α hB hL (fun _ => hne)
    · obtain ⟨-, -, t, χ, v, q, α, hB, hL⟩ := hB1d hT
      exact exists_isParameterChoice_of_blockBasis S 𝒜 hc0 hδ hδm hr (fun i => N0 (Fin.castLE hr i)) hueq0 χu hu𝒜0 hu0 a hlogA0
        hres hev_add hev_one hevKT hn0 hfin χ ξ v q α hB hL (fun h => absurd h hT)
  ·
    have hA : ExistsGeneratorWithUnitDerivative (restrictDerivationToSubalgebra S.kummerNormalization S.normalizedDerivation hδ) S.numRoots N0 := by
      by_contra h; exact hδm (R.1.mp h)
    let n' : Fin S.dim → E := fun l => (N0 l : E)
    have hn'lt : ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → n' i = S.regularParams i := by
      intro i h
      show ((N0 i : S.kummerNormalization) : E) = S.regularParams i
      have : i = Fin.castLE hr ⟨i, h⟩ := Fin.ext rfl
      rw [this, hueq0]
    have hd := normalizedDerivation_updateParameters S hc0 n' hn'lt 0 0 0
    have hcaseA : (updateParameters S n' 0 0 0).ExistsNonzeroParamResidue := by
      obtain ⟨l, hl, hne⟩ := hA
      refine ⟨l, hl, fun h0 => hne ?_⟩
      rw [residue_eq_zero_iff, hres, restrictDerivationToSubalgebra_apply]
      have : S.residueEval ((updateParameters S n' 0 0 0).normalizedDerivation (n' l)) = 0 := h0
      rwa [hd] at this
    refine ⟨n', 0, 0, 0, hn'lt, fun l => (N0 l).2, fun l => ⟨χn l, (N0 l).2, hN0𝒜 l⟩, ?_,
      fun _ _ => rfl, fun h => absurd hcaseA h, fun _ => zero_mem _, fun h => absurd hcaseA h,
      fun _ _ => rfl, fun h => absurd hcaseA h⟩
    rw [← hspanN0]
    congr 1
    ext x
    exact ⟨fun ⟨i, hi⟩ => ⟨i, Subtype.ext hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, by rw [← hi]⟩⟩

end Foliation.Curves.LocalToGlobal
