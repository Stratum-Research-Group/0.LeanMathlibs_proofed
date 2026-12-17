import Foliation.Curves.LocalToGlobal.HomogeneousBlockBases

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing DirectSum Module

section Assembly

universe u

variable {k : Type*} [Field k] [CharZero k] {R Ξ : Type u} [CommRing R] [Algebra k R]
  [IsLocalRing R] [AddCommGroup Ξ] [DecidableEq Ξ] (𝒜 : Ξ → AddSubgroup R) [GradedRing 𝒜]

def ExistsGeneratorWithUnitDerivative (δ : Derivation k R R) (r : ℕ) {e : ℕ} (n : Fin e → R) : Prop :=
  ∃ l : Fin e, r ≤ (l : ℕ) ∧ residue R (δ (n l)) ≠ 0

def HasHomogeneousBasisLifts {ι' : Type*} {r : ℕ} (u : Fin r → R) (hu : ∀ i, u i ∈ maximalIdeal R)
    (χ : ι' → Ξ) (w : ι' → CotangentQuotient u hu) : Prop :=
  ∃ y : ι' → maximalIdeal R, (∀ p, (y p : R) ∈ 𝒜 (χ p)) ∧ (∀ p, toCotangentQuotient u hu (y p) = w p) ∧
    Ideal.span (Set.range u ∪ Set.range fun p => (y p : R)) = maximalIdeal R ∧
    LinearIndependent (ResidueField R)
      (Sum.elim (fun i => (maximalIdeal R).toCotangent ⟨u i, hu i⟩)
        (fun p => (maximalIdeal R).toCotangent (y p)))

theorem hasHomogeneousBasisLifts_of_isHomogeneousBlockBasis [IsNoetherianRing R] (hm : ∀ χ ≠ 0, ∀ x ∈ 𝒜 χ, x ∈ maximalIdeal R)
    {r : ℕ} (u : Fin r → R) (hu : ∀ i, u i ∈ maximalIdeal R)
    (hli : LinearIndependent (ResidueField R) fun i => (maximalIdeal R).toCotangent ⟨u i, hu i⟩)
    (ξ : Ξ) (f : CotangentQuotient u hu → CotangentQuotient u hu) {t : ℕ} {χ : Fin t → Ξ} {v : Fin t → CotangentQuotient u hu}
    {q : Fin t → ℕ} {α : ∀ j, Fin (q j) → ResidueField R}
    (hB : IsHomogeneousBlockBasis (cotangentQuotientGradedPiece 𝒜 u hu) ξ f t χ v q α) :
    HasHomogeneousBasisLifts 𝒜 u hu (fun p : Σ j, Fin (q j) => χ p.1 + (p.2 : ℕ) • ξ)
      (fun p => f^[p.2] (v p.1)) := by
  obtain ⟨-, -, hhom, -, hl, hs⟩ := hB
  obtain ⟨y, h1, h2, h3, h4, -⟩ := exists_homogeneous_lift_of_Nsp_basis 𝒜 hm u hu hli _ _ hhom hl hs
  exact ⟨y, h1, h2, h3, h4⟩

theorem linearIndependent_cotangent_of_span_eq_maximalIdeal {e : ℕ} (n : Fin e → R)
    (hspan : Ideal.span (Set.range n) = maximalIdeal R)
    (hdim : finrank (ResidueField R) (CotangentSpace R) = e) (hn : ∀ l, n l ∈ maximalIdeal R) :
    LinearIndependent (ResidueField R) fun l => (maximalIdeal R).toCotangent ⟨n l, hn l⟩ := by
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by rw [Fintype.card_fin, hdim])
  intro z _
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ z
  have hx : (x : R) ∈ Submodule.span R (Set.range n) := by
    have h0 : Submodule.span R (Set.range n) = maximalIdeal R := hspan
    rw [h0]; exact x.2
  obtain ⟨h, hh⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hx
  have e1 : x = ∑ l, h l • (⟨n l, hn l⟩ : maximalIdeal R) := by
    ext; simp [← hh]
  rw [e1, toCotangent_sum_smul n hn h]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

def IsGradedCotangentQuotientConnection (δ : Derivation k R R) (hδ : ∀ x ∈ maximalIdeal R, δ x ∈ maximalIdeal R) {r : ℕ}
    (u : Fin r → R) (hu : ∀ i, u i ∈ maximalIdeal R) (hlog : ∀ i, ∃ a, δ (u i) = a * u i)
    (ξ : Ξ) (e : ℕ) : Prop :=
  DirectSum.IsInternal (cotangentQuotientGradedPiece 𝒜 u hu) ∧ finrank (ResidueField R) (CotangentQuotient u hu) = e - r ∧
  (∀ (c : ResidueField R) (w : CotangentQuotient u hu), cotangentQuotientConnection δ hδ u hu hlog (c • w) =
    residueDerivation δ hδ c • w + c • cotangentQuotientConnection δ hδ u hu hlog w) ∧
  (∀ χ, ∀ w ∈ cotangentQuotientGradedPiece 𝒜 u hu χ, cotangentQuotientConnection δ hδ u hu hlog w ∈ cotangentQuotientGradedPiece 𝒜 u hu (χ + ξ))

def LinearConnectionBlockData (δ : Derivation k R R) (hδ : ∀ x ∈ maximalIdeal R, δ x ∈ maximalIdeal R) {r : ℕ}
    (u : Fin r → R) (hu : ∀ i, u i ∈ maximalIdeal R) (a : Fin r → R)
    (hlogA : ∀ i, δ (u i) = a i * u i) (ξ : Ξ) : Prop :=
  (∀ (c : ResidueField R) (w : CotangentQuotient u hu), cotangentQuotientConnection δ hδ u hu (fun i => ⟨a i, hlogA i⟩) (c • w) =
    c • cotangentQuotientConnection δ hδ u hu (fun i => ⟨a i, hlogA i⟩) w) ∧
  ∃ (t : ℕ) (χ : Fin t → Ξ) (v : Fin t → CotangentQuotient u hu) (q : Fin t → ℕ)
    (α : ∀ j, Fin (q j) → ResidueField R),
    IsHomogeneousBlockBasis (cotangentQuotientGradedPiece 𝒜 u hu) ξ (cotangentQuotientConnection δ hδ u hu (fun i => ⟨a i, hlogA i⟩)) t χ v q α ∧
    ((∃ i, residue R (a i) ≠ 0) ∨ ∃ j i, α j i ≠ 0) ∧
    HasHomogeneousBasisLifts 𝒜 u hu (fun p : Σ j, Fin (q j) => χ p.1 + (p.2 : ℕ) • ξ)
      (fun p => (⇑(cotangentQuotientConnection δ hδ u hu (fun i => ⟨a i, hlogA i⟩)))^[p.2] (v p.1))

def DegreeZeroConnectionBlockData (δ : Derivation k R R) (hδ : ∀ x ∈ maximalIdeal R, δ x ∈ maximalIdeal R) {r : ℕ}
    (u : Fin r → R) (hu : ∀ i, u i ∈ maximalIdeal R) (hlog : ∀ i, ∃ a, δ (u i) = a * u i)
    (ξ : Ξ) : Prop :=
  ξ = 0 ∧ (∀ χ, ∀ w ∈ cotangentQuotientGradedPiece 𝒜 u hu χ, cotangentQuotientConnection δ hδ u hu hlog w ∈ cotangentQuotientGradedPiece 𝒜 u hu χ) ∧
  ∃ (t : ℕ) (χ : Fin t → Ξ) (v : Fin t → CotangentQuotient u hu) (q : Fin t → ℕ)
    (α : ∀ j, Fin (q j) → ResidueField R),
    IsHomogeneousBlockBasis (cotangentQuotientGradedPiece 𝒜 u hu) ξ (cotangentQuotientConnection δ hδ u hu hlog) t χ v q α ∧
    HasHomogeneousBasisLifts 𝒜 u hu (fun p : Σ j, Fin (q j) => χ p.1 + (p.2 : ℕ) • ξ)
      (fun p => (⇑(cotangentQuotientConnection δ hδ u hu hlog))^[p.2] (v p.1))

theorem localDerivation_cases [IsNoetherianRing R] [Fintype Ξ]
    (hm : ∀ χ ≠ 0, ∀ x ∈ 𝒜 χ, x ∈ maximalIdeal R)
    (δ : Derivation k R R) (ξ : Ξ) (hξ : ∀ χ, ∀ x ∈ 𝒜 χ, δ x ∈ 𝒜 (χ + ξ))
    {r e : ℕ} (hr : r ≤ e) (n : Fin e → R) (χn : Fin e → Ξ) (hn𝒜 : ∀ l, n l ∈ 𝒜 (χn l))
    (hspan : Ideal.span (Set.range n) = maximalIdeal R)
    (hdim : finrank (ResidueField R) (CotangentSpace R) = e)
    (a : Fin r → R) (hlogA : ∀ i, δ (n (Fin.castLE hr i)) = a i * n (Fin.castLE hr i))
    (hgood : Statement.RankOne.IsLogCanonical k δ) :
    (¬ ExistsGeneratorWithUnitDerivative δ r n ↔ ∀ x ∈ maximalIdeal R, δ x ∈ maximalIdeal R) ∧
    ∀ (hδ : ∀ x ∈ maximalIdeal R, δ x ∈ maximalIdeal R)
      (hu : ∀ i : Fin r, n (Fin.castLE hr i) ∈ maximalIdeal R),
      IsGradedCotangentQuotientConnection 𝒜 δ hδ (fun i => n (Fin.castLE hr i)) hu (fun i => ⟨a i, hlogA i⟩) ξ e ∧
      (residueDerivation δ hδ = 0 → LinearConnectionBlockData 𝒜 δ hδ (fun i => n (Fin.castLE hr i)) hu a hlogA ξ) ∧
      (residueDerivation δ hδ ≠ 0 →
        DegreeZeroConnectionBlockData 𝒜 δ hδ (fun i => n (Fin.castLE hr i)) hu (fun i => ⟨a i, hlogA i⟩) ξ) := by
  have hn : ∀ l, n l ∈ maximalIdeal R := fun l => hspan ▸ Ideal.subset_span ⟨l, rfl⟩
  refine ⟨⟨fun hB x hx => ?_, fun hδ ⟨l, _, hl⟩ => hl ((residue_eq_zero_iff _).mpr (hδ _ (hn l)))⟩, ?_⟩
  ·
    have hnl : ∀ l, δ (n l) ∈ maximalIdeal R := by
      intro l
      by_cases hl : r ≤ (l : ℕ)
      · by_contra h
        exact hB ⟨l, hl, fun h0 => h ((residue_eq_zero_iff _).mp h0)⟩
      · have hl' : l = Fin.castLE hr ⟨l, by omega⟩ := Fin.ext rfl
        rw [hl', hlogA]
        exact Ideal.mul_mem_left _ _ (hn _)
    have hx' : x ∈ Submodule.span R (Set.range n) := by
      have h0 : Submodule.span R (Set.range n) = maximalIdeal R := hspan
      rw [h0]; exact hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem y hy => obtain ⟨l, rfl⟩ := hy; exact hnl l
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul c y hy' hy =>
      have hym : y ∈ maximalIdeal R := by
        have h0 : Submodule.span R (Set.range n) = maximalIdeal R := hspan
        rw [← h0]; exact hy'
      rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (Ideal.mul_mem_left _ _ hy) (Ideal.mul_mem_right _ _ hym)
  intro hδ hu
  set u : Fin r → R := fun i => n (Fin.castLE hr i) with hu_def
  have hu𝒜 : ∀ i, ∃ χ, u i ∈ 𝒜 χ := fun i => ⟨χn _, hn𝒜 _⟩
  have hli : LinearIndependent (ResidueField R) fun i => (maximalIdeal R).toCotangent ⟨u i, hu i⟩ :=
    (linearIndependent_cotangent_of_span_eq_maximalIdeal n hspan hdim hn).comp (Fin.castLE hr) (Fin.castLE_injective hr)
  have hlog : ∀ i, ∃ a, δ (u i) = a * u i := fun i => ⟨a i, hlogA i⟩
  refine ⟨⟨isInternal_cotangentQuotientGradedPiece 𝒜 hm u hu hu𝒜, ?_, cotangentQuotientConnection_smul δ hδ u hu hlog,
    fun χ w hw => cotangentQuotientConnection_mem_gradedPiece 𝒜 hm δ hδ u hu hlog ξ hξ hw⟩, fun hT => ?_, fun hT => ?_⟩
  · have h1 := (finrank_Nsp_add u hu hli).trans hdim
    exact (Nat.sub_eq_of_eq_add h1.symm).symm
  · obtain ⟨hlin, t, χ, v, q, α, hB, hne⟩ := exists_homogeneousBlockBasis_of_residueDerivation_eq_zero 𝒜 hm δ hδ u hu hu𝒜 a hlogA hli ξ hξ hT hgood
    exact ⟨hlin, t, χ, v, q, α, hB, hne, hasHomogeneousBasisLifts_of_isHomogeneousBlockBasis 𝒜 hm u hu hli ξ _ hB⟩
  · obtain ⟨hξ0, hstab, t, χ, v, q, α, hB⟩ := exists_homogeneousBlockBasis_of_residueDerivation_ne_zero 𝒜 hm δ hδ u hu hu𝒜 hlog ξ hξ hT
    exact ⟨hξ0, hstab, t, χ, v, q, α, hB, hasHomogeneousBasisLifts_of_isHomogeneousBlockBasis 𝒜 hm u hu hli ξ _ hB⟩

end Assembly

end Foliation.Curves.LocalToGlobal
