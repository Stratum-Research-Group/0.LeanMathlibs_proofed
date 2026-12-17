import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PartRegularSystems
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.LocalDimensionCounts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
open IsLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (PresentationRing monomialX)

universe u

section

variable {R : Type*} [CommRing R] [IsLocalRing R]

def IsPartOfRegularSystemOfParameters {ι : Type*} [Fintype ι] (a : ι → R) : Prop :=
  (∀ i, a i ∈ maximalIdeal R) ∧ ∀ c : ι → R, (∑ i, c i * a i) ∈ maximalIdeal R ^ 2 → ∀ i, c i ∈ maximalIdeal R

theorem isPartOfRegularSystemOfParameters_iff_isPartRegularSystemOfParameters {n : ℕ} (a : Fin n → R) : IsPartOfRegularSystemOfParameters a ↔ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.IsPartRegularSystemOfParameters a := Iff.rfl

theorem isPartOfRegularSystemOfParameters_iff_independentInCotangentSpace {n : ℕ} (a : Fin n → R) : IsPartOfRegularSystemOfParameters a ↔ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CotangentIndependence.IndependentInCotangentSpace a := Iff.rfl

theorem isPartOfRegularSystemOfParameters_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι'] (a : ι → R) (e : ι' ≃ ι) (h : IsPartOfRegularSystemOfParameters a) :
    IsPartOfRegularSystemOfParameters (a ∘ e) := by
  refine ⟨fun i => h.1 (e i), fun c hc i => ?_⟩
  have h2 := h.2 (c ∘ e.symm) (by
    rw [← Equiv.sum_comp e]; simpa using hc)
  simpa using h2 (e i)

theorem isPartOfRegularSystemOfParameters_comp_equiv_iff {ι ι' : Type*} [Fintype ι] [Fintype ι'] (a : ι → R) (e : ι' ≃ ι) :
    IsPartOfRegularSystemOfParameters (a ∘ e) ↔ IsPartOfRegularSystemOfParameters a := by
  refine ⟨fun h => ?_, isPartOfRegularSystemOfParameters_comp_equiv a e⟩
  have := isPartOfRegularSystemOfParameters_comp_equiv (a ∘ e) e.symm h
  simpa [Function.comp_def] using this

theorem fin_append_eq_sum_elim_comp {n k : ℕ} {α : Type*} (a : Fin n → α) (b : Fin k → α) :
    Fin.append a b = Sum.elim a b ∘ finSumFinEquiv.symm := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem isPartOfRegularSystemOfParameters_finAppend_iff {n k : ℕ} (a : Fin n → R) (b : Fin k → R) :
    IsPartOfRegularSystemOfParameters (Fin.append a b) ↔ IsPartOfRegularSystemOfParameters (Sum.elim a b) := by
  rw [fin_append_eq_sum_elim_comp]; exact isPartOfRegularSystemOfParameters_comp_equiv_iff _ _

theorem mem_maximalIdeal_of_map_mem {S : Type*} [CommRing S] [IsLocalRing S] (π : R →+* S) {c : R}
    (h : π c ∈ maximalIdeal S) : c ∈ maximalIdeal R := by
  by_contra hc
  have hu : IsUnit c := by simpa [mem_maximalIdeal, mem_nonunits_iff] using hc
  exact (mem_maximalIdeal _).1 h (hu.map π)

theorem sum_mul_mem_maximalIdeal_sq {ι : Type*} [Fintype ι] (c x : ι → R) (hc : ∀ i, c i ∈ maximalIdeal R)
    (hx : ∀ i, x i ∈ maximalIdeal R) : (∑ i, c i * x i) ∈ maximalIdeal R ^ 2 :=
  Ideal.sum_mem _ fun i _ => by rw [pow_two]; exact Ideal.mul_mem_mul (hc i) (hx i)

theorem isPartOfRegularSystemOfParameters_sum_elim_of_map {S : Type*} [CommRing S] [IsLocalRing S] (π : R →+* S) [IsLocalHom π]
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] (a : ι → R) (x : ι' → R) (ha : IsPartOfRegularSystemOfParameters a) (ha0 : ∀ j, π (a j) = 0)
    (hx : ∀ l, x l ∈ maximalIdeal R) (hxπ : IsPartOfRegularSystemOfParameters (fun l => π (x l))) : IsPartOfRegularSystemOfParameters (Sum.elim a x) := by
  refine ⟨fun i => ?_, fun c hc => ?_⟩
  · cases i with
    | inl j => exact ha.1 j
    | inr l => exact hx l
  rw [Fintype.sum_sum_type] at hc
  simp only [Sum.elim_inl, Sum.elim_inr] at hc
  have hπc : ∀ l, c (Sum.inr l) ∈ maximalIdeal R := by
    intro l
    apply mem_maximalIdeal_of_map_mem π
    apply hxπ.2 (fun l => π (c (Sum.inr l)))
    have hm : π (∑ j, c (Sum.inl j) * a j + ∑ l, c (Sum.inr l) * x l) ∈ maximalIdeal S ^ 2 := by
      have h1 : Ideal.map π (maximalIdeal R ^ 2) ≤ maximalIdeal S ^ 2 := by
        rw [Ideal.map_pow]
        exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun y hy => Ideal.mem_comap.2 (map_nonunit π y hy)) 2
      exact h1 (Ideal.mem_map_of_mem π hc)
    simpa [map_add, map_sum, map_mul, ha0] using hm
  have h2 : ∑ j, c (Sum.inl j) * a j ∈ maximalIdeal R ^ 2 := by
    have := Ideal.sub_mem _ hc (sum_mul_mem_maximalIdeal_sq (fun l => c (Sum.inr l)) x hπc hx)
    simpa using this
  intro i
  cases i with
  | inl j => exact ha.2 _ h2 j
  | inr l => exact hπc l

theorem isPartOfRegularSystemOfParameters_of_sub_mem_span {ι ι' : Type*} [Fintype ι] [Fintype ι'] (a a' : ι → R) (y : ι' → R)
    (hd : ∀ j, a' j - a j ∈ Ideal.span (Set.range y)) (h : IsPartOfRegularSystemOfParameters (Sum.elim a y)) : IsPartOfRegularSystemOfParameters (Sum.elim a' y) := by
  classical
  have hu : ∀ j, ∃ u : ι' → R, ∑ l, u l * y l = a' j - a j := fun j =>
    (Ideal.mem_span_range_iff_exists_fun).1 (hd j)
  choose u hu using hu
  have hy : ∀ l, y l ∈ maximalIdeal R := fun l => h.1 (Sum.inr l)
  refine ⟨fun i => ?_, fun c hc => ?_⟩
  · cases i with
    | inl j =>
      have : a' j = a j + ∑ l, u j l * y l := by rw [hu j]; ring
      simp only [Sum.elim_inl]
      rw [this]
      exact Ideal.add_mem _ (h.1 (Sum.inl j)) (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hy l))
    | inr l => exact hy l
  let c' : ι ⊕ ι' → R := Sum.elim (fun j => c (Sum.inl j)) (fun l => c (Sum.inr l) + ∑ j, c (Sum.inl j) * u j l)
  have heq : ∑ i, c' i * Sum.elim a y i = ∑ i, c i * Sum.elim a' y i := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, c']
    have ha' : ∀ j, a' j = a j + ∑ l, u j l * y l := fun j => by rw [hu j]; ring
    simp only [ha', mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    have hs : ∑ x : ι', ∑ i : ι, c (Sum.inl i) * u i x * y x = ∑ x : ι, ∑ i : ι', c (Sum.inl x) * (u x i * y i) := by
      rw [Finset.sum_comm]; simp only [mul_assoc]
    rw [hs]; ring
  have h2 := h.2 c' (by rw [heq]; exact hc)
  intro i
  cases i with
  | inl j => exact h2 (Sum.inl j)
  | inr l =>
    have h3 := h2 (Sum.inr l)
    have : c (Sum.inr l) = c' (Sum.inr l) - ∑ j, c (Sum.inl j) * u j l := by simp [c']
    rw [this]
    refine Ideal.sub_mem _ h3 (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (h2 (Sum.inl j)))

theorem map_mem_maximalIdeal_of_surjective {S : Type*} [CommRing S] [IsLocalRing S] (ρ : R →+* S) (hρ : Function.Surjective ρ)
    {y : R} (hy : y ∈ maximalIdeal R) : ρ y ∈ maximalIdeal S := by
  intro hu
  obtain ⟨z, hz⟩ := hρ (hu.unit⁻¹ : Sˣ)
  have h1 : ρ (1 - y * z) = 0 := by rw [map_sub, map_one, map_mul, hz]; simp
  have hk : 1 - y * z ∈ maximalIdeal R := by
    by_contra hn
    have hu' : IsUnit (1 - y * z) := by simpa [mem_maximalIdeal, mem_nonunits_iff] using hn
    have := hu'.map ρ
    rw [h1] at this
    exact not_isUnit_zero this
  have : (1 : R) ∈ maximalIdeal R := by
    have := Ideal.add_mem _ hk (Ideal.mul_mem_right z _ hy)
    simpa using this
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem isPartOfRegularSystemOfParameters_map_of_ker_le_span {S : Type*} [CommRing S] [IsLocalRing S] (ρ : R →+* S) (hρ : Function.Surjective ρ)
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] (b : ι → R) (y : ι' → R)
    (hker : RingHom.ker ρ ≤ Ideal.span (Set.range b)) (h : IsPartOfRegularSystemOfParameters (Sum.elim b y)) : IsPartOfRegularSystemOfParameters (fun l => ρ (y l)) := by
  classical
  refine ⟨fun l => map_mem_maximalIdeal_of_surjective ρ hρ (h.1 (Sum.inr l)), fun c' hc l => ?_⟩
  choose c hc' using fun l => hρ (c' l)
  have hmS : maximalIdeal S = Ideal.map ρ (maximalIdeal R) := by
    refine le_antisymm (fun s hs => ?_) (Ideal.map_le_iff_le_comap.2 fun y hy =>
      Ideal.mem_comap.2 (map_mem_maximalIdeal_of_surjective ρ hρ hy))
    obtain ⟨y, rfl⟩ := hρ s
    refine Ideal.mem_map_of_mem ρ ?_
    by_contra hn
    have hu : IsUnit y := by simpa [mem_maximalIdeal, mem_nonunits_iff] using hn
    exact (mem_maximalIdeal _).1 hs (hu.map ρ)
  have hc2 : ρ (∑ l, c l * y l) ∈ Ideal.map ρ (maximalIdeal R ^ 2) := by
    rw [Ideal.map_pow, ← hmS]
    simpa [map_sum, map_mul, hc'] using hc
  obtain ⟨z, hz, hzρ⟩ := (Ideal.mem_map_iff_of_surjective ρ hρ).1 hc2
  have hk : ∑ l, c l * y l - z ∈ Ideal.span (Set.range b) :=
    hker (RingHom.mem_ker.2 (by rw [map_sub, hzρ, sub_self]))
  obtain ⟨e, he⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hk
  have h2 := h.2 (Sum.elim (fun j => -e j) c) (by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
    have : -∑ j, e j * b j + ∑ l, c l * y l = z := by rw [he]; ring
    rw [this]; exact hz)
  rw [← hc' l]
  exact map_mem_maximalIdeal_of_surjective ρ hρ (h2 (Sum.inr l))

end

section

variable {Λ : Type u} [CommRing Λ] {κ : Type u} [Field κ] {p : ℕ} [CharP κ p] {r N c m : ℕ}

noncomputable abbrev polynomialReduction (red : Λ →+* κ) : PresentationRing Λ r N →+* MvPolynomial (Fin r ⊕ Fin N) κ := MvPolynomial.map red

theorem polynomialReduction_natCast (red : Λ →+* κ) : polynomialReduction (r := r) (N := N) red (p : PresentationRing Λ r N) = 0 := by
  rw [map_natCast]; exact CharP.cast_eq_zero _ p

theorem polynomialReduction_monomialX (red : Λ →+* κ) (α : Fin r → ℕ) :
    polynomialReduction (N := N) red (monomialX α) = ∏ i, MvPolynomial.X (Sum.inl i) ^ α i := by
  simp [monomialX, map_prod, map_pow]

theorem map_mem_span_monomialX_iff_reduction_mem {A : Type u} [CommRing A] [Algebra Λ A] (red : Λ →+* κ) (hred : Function.Surjective red)
    (t : Fin m → Λ) (hker : RingHom.ker red = Ideal.span (insert (p : Λ) (Set.range t)))
    {M : Type*} [AddCommMonoid M] (w : Fin r ⊕ Fin N → M)
    (ψ : PresentationRing Λ r N →ₐ[Λ] A) (hψ : Function.Surjective ψ) (α : Fin r → ℕ) (g₀ : PresentationRing Λ r N)
    (h : Fin m → PresentationRing Λ r N) (f : Fin c → PresentationRing Λ r N) (δ₁ : PresentationRing Λ r N)
    (hg : ψ ((p : PresentationRing Λ r N) - monomialX α * g₀) = 0) (hh : ∀ l, ψ (MvPolynomial.C (t l) - monomialX α * h l) = 0)
    (hpres : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsFreeConormalPresentation w ψ p α t g₀ h f δ₁) (x : PresentationRing Λ r N) :
    ψ x ∈ Ideal.span {ψ (monomialX α)} ↔
      polynomialReduction red δ₁ * polynomialReduction red x ∈ Ideal.span (Set.range (fun k => polynomialReduction red (f k))) ⊔
        Ideal.span {polynomialReduction red (monomialX α)} := by
  classical
  obtain ⟨hδ0, hδ1, hf, hδker, -⟩ := hpres
  have hψδ : ψ δ₁ = 1 := by
    have := RingHom.mem_ker.1 hδ1; simpa [sub_eq_zero] using this
  have hred_t : ∀ l, red (t l) = 0 := fun l => by
    rw [← RingHom.mem_ker, hker]; exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨l, rfl⟩)
  set J := Ideal.span (Set.range (fun k => polynomialReduction red (f k))) ⊔ Ideal.span {polynomialReduction red (monomialX (N := N) α)} with hJ
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hx
    obtain ⟨x', rfl⟩ := hψ a
    have hk : x - monomialX α * x' ∈ RingHom.ker ψ.toRingHom := by
      rw [RingHom.mem_ker]; simp [map_sub, map_mul, ← ha, mul_comm]
    have h1 := hδker _ hk
    have h2 : polynomialReduction red (δ₁ * (x - monomialX α * x')) ∈ J := by
      have hle : Ideal.span (Set.range f ∪ {(p : PresentationRing Λ r N) - monomialX α * g₀} ∪
          Set.range (fun l => MvPolynomial.C (t l) - monomialX α * h l)) ≤ J.comap (polynomialReduction red) := by
        rw [Ideal.span_le]
        rintro y ((⟨k, rfl⟩ | rfl) | ⟨l, rfl⟩)
        · exact Ideal.mem_sup_left (Ideal.subset_span ⟨k, rfl⟩)
        · show polynomialReduction red _ ∈ J
          rw [map_sub, polynomialReduction_natCast, zero_sub, map_mul]
          exact (Ideal.neg_mem_iff _).2 (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
        · show polynomialReduction red _ ∈ J
          rw [map_sub, map_mul]
          simp only [polynomialReduction, MvPolynomial.map_C, hred_t, map_zero, zero_sub]
          exact (Ideal.neg_mem_iff _).2 (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
      exact hle h1
    have : polynomialReduction red δ₁ * polynomialReduction red x = polynomialReduction red (δ₁ * (x - monomialX α * x')) +
        polynomialReduction red (monomialX α) * (polynomialReduction red δ₁ * polynomialReduction red x') := by
      simp only [map_mul, map_sub]; ring
    rw [this]
    exact Ideal.add_mem _ h2 (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
  · intro hx
    set P : PresentationRing Λ r N →+* MvPolynomial (Fin r ⊕ Fin N) κ := MvPolynomial.map red with hP
    have hsurj : Function.Surjective P := MvPolynomial.map_surjective red hred
    set J0 : Ideal (PresentationRing Λ r N) := Ideal.span (Set.range f) ⊔ Ideal.span {monomialX α} with hJ0
    have hJmap : J = J0.map P := by
      rw [hJ, hJ0, Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, ← Set.range_comp]
      rfl
    have hmem : δ₁ * x ∈ J0 ⊔ RingHom.ker P := by
      have : δ₁ * x ∈ (J0.map P).comap P := by
        rw [Ideal.mem_comap, map_mul, ← hJmap]; exact hx
      rwa [Ideal.comap_map_of_surjective _ hsurj, ← RingHom.ker_eq_comap_bot] at this
    have hle : J0 ⊔ RingHom.ker P ≤
        (Ideal.span {ψ (monomialX α)}).comap ψ.toRingHom := by
      refine sup_le ?_ ?_
      · rw [hJ0, sup_le_iff, Ideal.span_le, Ideal.span_le]
        refine ⟨?_, ?_⟩
        · rintro y ⟨k, rfl⟩
          change ψ (f k) ∈ Ideal.span {ψ (monomialX α)}
          rw [(hf k).2]; exact Ideal.zero_mem _
        · rintro y rfl
          change ψ (monomialX α) ∈ Ideal.span {ψ (monomialX α)}
          exact Ideal.mem_span_singleton_self _
      · rw [hP, MvPolynomial.ker_map, hker, Ideal.map_span, Ideal.span_le]
        rintro y ⟨z, hz, rfl⟩
        change ψ (MvPolynomial.C z) ∈ Ideal.span {ψ (monomialX α)}
        rcases hz with rfl | ⟨l, rfl⟩
        · have : ψ (MvPolynomial.C (p : Λ)) = ψ (monomialX α) * ψ g₀ := by
            have h0 := hg
            rw [map_sub, sub_eq_zero, map_mul] at h0
            rw [map_natCast, h0]
          rw [this]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
        · have : ψ (MvPolynomial.C (t l)) = ψ (monomialX α) * ψ (h l) := by
            have h0 := hh l
            rw [map_sub, sub_eq_zero, map_mul] at h0
            exact h0
          rw [this]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    have := hle hmem
    rw [Ideal.mem_comap] at this
    simpa [map_mul, hψδ] using this

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
