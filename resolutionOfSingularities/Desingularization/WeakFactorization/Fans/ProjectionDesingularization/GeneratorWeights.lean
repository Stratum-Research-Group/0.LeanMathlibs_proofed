import Desingularization.WeakFactorization.Fans.ProjectionDesingularization.CircuitRelations
import Desingularization.WeakFactorization.Fans.LatticeMultiplicity
import Desingularization.WeakFactorization.Fans.MultiplicityExchangeFormula
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.ProjectionDesingularization
open Desingularization.WeakFactorization

variable {m : ℕ}

noncomputable def natProfile (h R K : ℕ) : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ :=
  let b := if R ≤ 1 then 0 else 1
  let c := if b = 0 then 0 else K
  toLex (h, toLex (b, toLex (c, if c = 0 then 0 else R)))

theorem coneProfile_eq_natProfile (η : Finset (Fin (m + 1) → ℤ)) : coneInvariant η = natProfile (maxSubsetMultiplicity η) (maxMultiplicityCount η) (maxCircuitCard η) := rfl

theorem natProfile_lt_of_lt {h h' R R' K K' : ℕ} (hl : h < h') : natProfile h R K < natProfile h' R' K' := by
  exact Prod.Lex.toLex_lt_toLex.2 (Or.inl hl)

def RatLinearIndependent (κ : Finset (Fin (m + 1) → ℤ)) : Prop :=
  LinearIndependent ℚ (fun u : (κ : Set (Fin (m + 1) → ℤ)) => toRatVec (u : Fin (m + 1) → ℤ))

theorem RatLinearIndependent.mono {κ s : Finset (Fin (m + 1) → ℤ)} (h : RatLinearIndependent κ) (hs : s ⊆ κ) : RatLinearIndependent s := by
  exact LinearIndependent.comp h (Set.inclusion (Finset.coe_subset.2 hs)) (Set.inclusion_injective _)

private theorem li_subtype_iff {V : Type*} [AddCommGroup V] [Module ℚ V]
    (s : Finset (Fin (m + 1) → ℤ)) (f : (Fin (m + 1) → ℤ) → V) :
    LinearIndependent ℚ (fun u : (s : Set (Fin (m + 1) → ℤ)) => f u) ↔
      ∀ c : (Fin (m + 1) → ℤ) → ℚ, ∑ u ∈ s, c u • f u = 0 → ∀ u ∈ s, c u = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro H c hc u hu
    refine H (fun i => c i) ?_ ⟨u, hu⟩
    rw [← hc]
    exact Finset.sum_finset_coe (fun u => c u • f u) s
  · intro H g hg i
    have key := H (fun u => if hu : u ∈ s then g ⟨u, hu⟩ else 0) ?_ i i.2
    · simpa using key
    · rw [← hg, ← Finset.sum_finset_coe _ s]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp

private theorem pi_iff (σ : Finset (Fin (m + 1) → ℤ)) :
    ProjectionIndependent σ ↔
      ∀ c : (Fin (m + 1) → ℤ) → ℚ, ∑ u ∈ σ, c u • projRat (toRatVec u) = 0 → ∀ u ∈ σ, c u = 0 :=
  li_subtype_iff σ (fun u => projRat (toRatVec u))

theorem projectionIndependent_of_coeff {s : Finset (Fin (m + 1) → ℤ)} (hpr : ∀ u ∈ s, projInt u ≠ 0)
    (h : ∀ c : (Fin (m + 1) → ℤ) → ℚ, ∑ u ∈ s, c u • projPrimitive u = 0 → ∀ u ∈ s, c u = 0) : ProjectionIndependent s := by
  rw [pi_iff]
  intro c hc u hu
  have key := h (fun u => c u * projScale u) ?_ u hu
  · exact (mul_eq_zero.1 key).resolve_right (projScale_pos (hpr u hu)).ne'
  · rw [← hc]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [projRat_eq_projScale_smul, smul_smul]

theorem projMultiplicity_ne_zero_iff {γ : Finset (Fin (m + 1) → ℤ)} : projectionMultiplicity γ ≠ 0 ↔ ProjectionIndependent γ := by
  unfold projectionMultiplicity
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => relIndex_ne_zero_of_projectionIndependent h⟩
  · exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩

private theorem rel_parts {κ : Finset (Fin (m + 1) → ℤ)} {r : (Fin (m + 1) → ℤ) → ℚ}
    (hr : IsProjectedRelation κ r) :
    (∃ u ∈ κ, r u ≠ 0) ∧ ∑ u ∈ κ, r u • toRatVec (primitivePart (projInt u)) = 0 := hr

private theorem projScale_ne_zero_of_pi {σ : Finset (Fin (m + 1) → ℤ)} (h : ProjectionIndependent σ)
    {u : Fin (m + 1) → ℤ} (hu : u ∈ σ) : projScale u ≠ 0 := by
  intro h0
  have hne := (show LinearIndependent ℚ (fun v : (σ : Set (Fin (m + 1) → ℤ)) =>
    projRat (toRatVec (v : Fin (m + 1) → ℤ))) from h).ne_zero ⟨u, hu⟩
  apply hne
  show projRat (toRatVec u) = 0
  rw [projRat_eq_projScale_smul, h0, zero_smul]

private theorem coeff_zero_of_pi {σ : Finset (Fin (m + 1) → ℤ)} (h : ProjectionIndependent σ)
    (c : (Fin (m + 1) → ℤ) → ℚ) (hc : ∑ u ∈ σ, c u • projPrimitive u = 0) : ∀ u ∈ σ, c u = 0 := by
  have key := (pi_iff σ).1 h (fun u => c u / projScale u) ?_
  · intro u hu
    exact (div_eq_zero_iff.1 (key u hu)).resolve_right (projScale_ne_zero_of_pi h hu)
  · rw [← hc]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [projRat_eq_projScale_smul, smul_smul, div_mul_cancel₀ _ (projScale_ne_zero_of_pi h hu)]

theorem exists_support_not_mem {κ γ : Finset (Fin (m + 1) → ℤ)} {r : (Fin (m + 1) → ℤ) → ℚ} (hr : IsProjectedRelation κ r)
    (hγ : γ ⊆ κ) (hi : ProjectionIndependent γ) : ∃ x ∈ κ, r x ≠ 0 ∧ x ∉ γ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨u, hu, hru⟩ := (rel_parts hr).1
  have hsum : ∑ z ∈ γ, r z • toRatVec (primitivePart (projInt z)) = 0 := by
    rw [← (rel_parts hr).2]
    refine Finset.sum_subset hγ fun z hzκ hzγ => ?_
    have hz0 : r z = 0 := by
      by_contra h
      exact hzγ (hcon z hzκ h)
    rw [hz0, zero_smul]
  exact hru (coeff_zero_of_pi hi r hsum u (hcon u hu hru))

theorem projectionIndependent_erase {κ : Finset (Fin (m + 1) → ℤ)} (hind : RatLinearIndependent κ) (hpr : ∀ u ∈ κ, projInt u ≠ 0)
    {r : (Fin (m + 1) → ℤ) → ℚ} (hr : IsProjectedRelation κ r) {x : Fin (m + 1) → ℤ} (hx : x ∈ κ) (hrx : r x ≠ 0) :
    ProjectionIndependent (κ.erase x) := by
  apply projectionIndependent_of_coeff (fun u hu => hpr u (Finset.mem_of_mem_erase hu))
  intro c hc
  have hsum : ∑ u ∈ κ, (if u = x then (0 : ℚ) else c u) • toRatVec (primitivePart (projInt u)) = 0 := by
    rw [← Finset.add_sum_erase κ
      (fun u => (if u = x then (0 : ℚ) else c u) • toRatVec (primitivePart (projInt u))) hx]
    simp only [↓reduceIte, zero_smul, zero_add]
    rw [← hc]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [if_neg (Finset.ne_of_mem_erase hu)]
  obtain ⟨t, ht⟩ := relation_unique (r' := fun u => if u = x then (0 : ℚ) else c u) hind hpr hr hsum
  have ht0 : t = 0 := by
    have hx' := ht x hx
    simp only [↓reduceIte] at hx'
    exact (mul_eq_zero.1 hx'.symm).resolve_right hrx
  intro u hu
  have hu' := ht u (Finset.mem_of_mem_erase hu)
  simp only [if_neg (Finset.ne_of_mem_erase hu), ht0, zero_mul] at hu'
  exact hu'

theorem not_projectionIndependent_erase {κ : Finset (Fin (m + 1) → ℤ)} {r : (Fin (m + 1) → ℤ) → ℚ} (hr : IsProjectedRelation κ r)
    {x : Fin (m + 1) → ℤ} (hx : x ∈ κ) (hrx : r x = 0) : ¬ ProjectionIndependent (κ.erase x) := by
  intro hind
  obtain ⟨u, hu, hru⟩ := (rel_parts hr).1
  have hux : u ≠ x := fun h => hru (by rw [h]; exact hrx)
  have hsum : ∑ z ∈ κ.erase x, r z • toRatVec (primitivePart (projInt z)) = 0 := by
    have h2 := (rel_parts hr).2
    rw [← Finset.add_sum_erase κ _ hx] at h2
    simpa only [hrx, zero_smul, zero_add] using h2
  exact hru (coeff_zero_of_pi hind r hsum u (Finset.mem_erase.2 ⟨hux, hu⟩))

noncomputable abbrev generatorWeight (κ : Finset (Fin (m + 1) → ℤ)) (x : Fin (m + 1) → ℤ) : ℕ := projectionMultiplicity (κ.erase x)

theorem generatorWeight_ne_zero_iff {κ : Finset (Fin (m + 1) → ℤ)} (hind : RatLinearIndependent κ) (hpr : ∀ u ∈ κ, projInt u ≠ 0)
    {r : (Fin (m + 1) → ℤ) → ℚ} (hr : IsProjectedRelation κ r) {x : Fin (m + 1) → ℤ} (hx : x ∈ κ) : generatorWeight κ x ≠ 0 ↔ r x ≠ 0 := by
  show projectionMultiplicity (κ.erase x) ≠ 0 ↔ r x ≠ 0
  rw [projMultiplicity_ne_zero_iff]
  constructor
  · intro h hrx
    exact not_projectionIndependent_erase hr hx hrx h
  · intro h
    exact projectionIndependent_erase hind hpr hr hx h

theorem generatorWeight_ratio (hX : MultiplicityExchangeFormula) {κ : Finset (Fin (m + 1) → ℤ)} (hind : RatLinearIndependent κ) (hpr : ∀ u ∈ κ, projInt u ≠ 0)
    {r : (Fin (m + 1) → ℤ) → ℚ} (hr : IsProjectedRelation κ r) {x y : Fin (m + 1) → ℤ} (hxk : x ∈ κ) (hyk : y ∈ κ)
    (hrx : r x ≠ 0) : (generatorWeight κ y : ℚ) * |r x| = |r y| * generatorWeight κ x := by
  by_cases hyx : y = x
  · subst hyx
    exact mul_comm _ _
  · have hγ := projectionIndependent_erase hind hpr hr hxk hrx
    have hyγ : y ∈ κ.erase x := Finset.mem_erase.2 ⟨hyx, hyk⟩
    have hxγ : x ∉ κ.erase x := Finset.notMem_erase x κ
    have hrel : r x • toRatVec (primitivePart (projInt x)) =
        ∑ z ∈ κ.erase x, (fun z => -r z) z • toRatVec (primitivePart (projInt z)) := by
      have h2 := (rel_parts hr).2
      rw [← Finset.add_sum_erase κ _ hxk] at h2
      simp only [neg_smul, Finset.sum_neg_distrib]
      exact eq_neg_of_add_eq_zero_left h2
    have key := hX m (κ.erase x) y x (r x) (fun z => -r z) hγ hyγ hxγ hrx hrel
    have hins : insert x ((κ.erase x).erase y) = κ.erase y := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨h1, _, h3⟩)
        · exact ⟨fun h => hyx h.symm, hxk⟩
        · exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩
        by_cases hz : z = x
        · exact Or.inl hz
        · exact Or.inr ⟨h1, hz, h2⟩
    rw [hins] at key
    show (projectionMultiplicity (κ.erase y) : ℚ) * |r x| = |r y| * projectionMultiplicity (κ.erase x)
    simpa only [abs_neg] using key

theorem maxWeight_eq_sup {κ : Finset (Fin (m + 1) → ℤ)} (hind : RatLinearIndependent κ) (hpr : ∀ u ∈ κ, projInt u ≠ 0)
    {r : (Fin (m + 1) → ℤ) → ℚ} (hr : IsProjectedRelation κ r) : maxSubsetMultiplicity κ = κ.sup (generatorWeight κ) := by
  unfold maxSubsetMultiplicity
  apply le_antisymm
  · apply Finset.sup_le
    intro σ hσ
    rw [Finset.mem_powerset] at hσ
    by_cases hi : ProjectionIndependent σ
    · obtain ⟨x, hx, hrx, hxσ⟩ := exists_support_not_mem hr hσ hi
      have hsub : σ ⊆ κ.erase x := fun z hz =>
        Finset.mem_erase.2 ⟨fun h => hxσ (by rw [← h]; exact hz), hσ hz⟩
      exact le_trans (multiplicity_monotone m σ (κ.erase x) hsub (projectionIndependent_erase hind hpr hr hx hrx))
        (Finset.le_sup (f := generatorWeight κ) hx)
    · have h0 : projectionMultiplicity σ = 0 := by
        by_contra h
        exact hi (projMultiplicity_ne_zero_iff.1 h)
      rw [h0]
      exact Nat.zero_le _
  · apply Finset.sup_le
    intro x _
    exact Finset.le_sup (f := projectionMultiplicity) (Finset.mem_powerset.2 (Finset.erase_subset x κ))

theorem maxIndependent_eq_image_erase {κ : Finset (Fin (m + 1) → ℤ)} (hind : RatLinearIndependent κ) (hpr : ∀ u ∈ κ, projInt u ≠ 0)
    {r : (Fin (m + 1) → ℤ) → ℚ} (hr : IsProjectedRelation κ r) :
    maximalIndependentSubsets κ = (κ.filter (fun x => r x ≠ 0)).image (fun x => κ.erase x) := by
  unfold maximalIndependentSubsets
  ext γ
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
  constructor
  · rintro ⟨hγκ, hi, hmax⟩
    obtain ⟨x, hx, hrx, hxγ⟩ := exists_support_not_mem hr hγκ hi
    refine ⟨x, ⟨hx, hrx⟩, ?_⟩
    have hsub : γ ⊆ κ.erase x := fun z hz =>
      Finset.mem_erase.2 ⟨fun h => hxγ (by rw [← h]; exact hz), hγκ hz⟩
    by_contra hne
    exact hmax (κ.erase x) (Finset.erase_subset x κ)
      (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h => hne h.symm⟩)
      (projectionIndependent_erase hind hpr hr hx hrx)
  · rintro ⟨x, ⟨hx, hrx⟩, rfl⟩
    refine ⟨Finset.erase_subset x κ, projectionIndependent_erase hind hpr hr hx hrx, ?_⟩
    intro γ' hγ' hss hi'
    have hγ'eq : γ' = κ := by
      obtain ⟨z, hzγ', hz⟩ := Finset.exists_of_ssubset hss
      have hzx : z = x := by
        by_contra h
        exact hz (Finset.mem_erase.2 ⟨h, hγ' hzγ'⟩)
      apply Finset.Subset.antisymm hγ'
      intro w hw
      by_cases hwx : w = x
      · rw [hwx, ← hzx]
        exact hzγ'
      · exact hss.subset (Finset.mem_erase.2 ⟨hwx, hw⟩)
    subst hγ'eq
    obtain ⟨u, hu, _, hnot⟩ := exists_support_not_mem hr (Finset.Subset.refl _) hi'
    exact hnot hu

theorem maxWeightCount_eq_card_filter {κ : Finset (Fin (m + 1) → ℤ)} (hind : RatLinearIndependent κ) (hpr : ∀ u ∈ κ, projInt u ≠ 0)
    {r : (Fin (m + 1) → ℤ) → ℚ} (hr : IsProjectedRelation κ r) :
    maxMultiplicityCount κ = (κ.filter (fun x => r x ≠ 0 ∧ generatorWeight κ x = maxSubsetMultiplicity κ)).card := by
  unfold maxMultiplicityCount
  rw [maxIndependent_eq_image_erase hind hpr hr, Finset.filter_image, Finset.card_image_of_injOn]
  · congr 1
    ext a
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  · intro a ha b _ hab
    have ha' : a ∈ κ := (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).1).1
    by_contra hne
    have hmem : a ∈ κ.erase b := Finset.mem_erase.2 ⟨hne, ha'⟩
    have hab' : κ.erase a = κ.erase b := hab
    rw [← hab'] at hmem
    exact Finset.notMem_erase a κ hmem

private theorem pi_mono {σ τ : Finset (Fin (m + 1) → ℤ)} (h : ProjectionIndependent τ) (hs : σ ⊆ τ) :
    ProjectionIndependent σ :=
  LinearIndependent.comp h (Set.inclusion (Finset.coe_subset.2 hs)) (Set.inclusion_injective _)

private theorem circ_parts {θ : Finset (Fin (m + 1) → ℤ)} (hθ : IsProjectedCircuit θ) :
    ¬ ProjectionIndependent θ ∧ ∀ θ' ⊂ θ, ProjectionIndependent θ' := hθ

theorem relation_support_isCircuit {κ : Finset (Fin (m + 1) → ℤ)} (hind : RatLinearIndependent κ) (hpr : ∀ u ∈ κ, projInt u ≠ 0)
    {r : (Fin (m + 1) → ℤ) → ℚ} (hr : IsProjectedRelation κ r) : IsProjectedCircuit (κ.filter (fun x => r x ≠ 0)) := by
  unfold IsProjectedCircuit
  refine ⟨?_, ?_⟩
  · intro hi
    obtain ⟨u, hu, hru⟩ := (rel_parts hr).1
    have hsum : ∑ z ∈ κ.filter (fun x => r x ≠ 0), r z • toRatVec (primitivePart (projInt z)) = 0 := by
      rw [← (rel_parts hr).2]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun z hzκ hz => ?_
      have hz0 : r z = 0 := by
        by_contra h
        exact hz (Finset.mem_filter.2 ⟨hzκ, h⟩)
      rw [hz0, zero_smul]
    exact hru (coeff_zero_of_pi hi r hsum u (Finset.mem_filter.2 ⟨hu, hru⟩))
  · intro θ' hθ'
    obtain ⟨x, hxθ, hxθ'⟩ := Finset.exists_of_ssubset hθ'
    rw [Finset.mem_filter] at hxθ
    have hsub : θ' ⊆ κ.erase x := fun z hz =>
      Finset.mem_erase.2 ⟨fun h => hxθ' (by rw [← h]; exact hz), (Finset.mem_filter.1 (hθ'.subset hz)).1⟩
    exact pi_mono (projectionIndependent_erase hind hpr hr hxθ.1 hxθ.2) hsub

theorem circuit_eq_relation_support {κ : Finset (Fin (m + 1) → ℤ)} (hind : RatLinearIndependent κ) (hpr : ∀ u ∈ κ, projInt u ≠ 0)
    {r : (Fin (m + 1) → ℤ) → ℚ} (hr : IsProjectedRelation κ r) {θ : Finset (Fin (m + 1) → ℤ)} (hθk : θ ⊆ κ) (hθ : IsProjectedCircuit θ) :
    θ = κ.filter (fun x => r x ≠ 0) := by
  have hθpr : ∀ u ∈ θ, projInt u ≠ 0 := fun u hu => hpr u (hθk hu)
  obtain ⟨r', hr', hr'0⟩ := exists_relation (circ_parts hθ).1 hθpr
  have hsum : ∑ u ∈ κ, r' u • toRatVec (primitivePart (projInt u)) = 0 := by
    rw [← Finset.sum_subset hθk (f := fun u => r' u • toRatVec (primitivePart (projInt u)))
      (fun z _ hz => by simp only [hr'0 z hz, zero_smul])]
    exact (rel_parts hr').2
  obtain ⟨t, ht⟩ := relation_unique hind hpr hr hsum
  have hne := relation_ne_zero_of_circuit hθ hr'
  obtain ⟨u0, hu0, _⟩ := (rel_parts hr').1
  have ht0 : t ≠ 0 := by
    intro h
    apply hne u0 hu0
    rw [ht u0 (hθk hu0), h, zero_mul]
  ext u
  rw [Finset.mem_filter]
  constructor
  · intro hu
    refine ⟨hθk hu, fun h => hne u hu ?_⟩
    rw [ht u (hθk hu), h, mul_zero]
  · rintro ⟨hu, hru⟩
    by_contra hnot
    have hu' := ht u hu
    rw [hr'0 u hnot] at hu'
    exact (mul_ne_zero ht0 hru) hu'.symm

theorem supportCount_eq_card_filter {κ : Finset (Fin (m + 1) → ℤ)} (hind : RatLinearIndependent κ) (hpr : ∀ u ∈ κ, projInt u ≠ 0)
    {r : (Fin (m + 1) → ℤ) → ℚ} (hr : IsProjectedRelation κ r) : maxCircuitCard κ = (κ.filter (fun x => r x ≠ 0)).card := by
  unfold maxCircuitCard
  apply le_antisymm
  · apply Finset.sup_le
    intro θ hθ
    rw [Finset.mem_filter, Finset.mem_powerset] at hθ
    exact le_of_eq (congrArg Finset.card (circuit_eq_relation_support hind hpr hr hθ.1 hθ.2))
  · exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), relation_support_isCircuit hind hpr hr⟩)

theorem sup_generatorWeight_pos {κ : Finset (Fin (m + 1) → ℤ)} (hind : RatLinearIndependent κ) (hpr : ∀ u ∈ κ, projInt u ≠ 0)
    {r : (Fin (m + 1) → ℤ) → ℚ} (hr : IsProjectedRelation κ r) : 0 < κ.sup (generatorWeight κ) := by
  obtain ⟨u, hu, hru⟩ := (rel_parts hr).1
  exact Finset.lt_sup_iff.2 ⟨u, hu, Nat.pos_of_ne_zero ((generatorWeight_ne_zero_iff hind hpr hr hu).2 hru)⟩

theorem coneProfile_eq_generatorWeight {κ : Finset (Fin (m + 1) → ℤ)} (hind : RatLinearIndependent κ) (hpr : ∀ u ∈ κ, projInt u ≠ 0)
    {r : (Fin (m + 1) → ℤ) → ℚ} (hr : IsProjectedRelation κ r) :
    coneInvariant κ = natProfile (κ.sup (generatorWeight κ)) (κ.filter (fun x => generatorWeight κ x = κ.sup (generatorWeight κ))).card
      (κ.filter (fun x => generatorWeight κ x ≠ 0)).card := by
  rw [coneProfile_eq_natProfile, maxWeightCount_eq_card_filter hind hpr hr,
    supportCount_eq_card_filter hind hpr hr, maxWeight_eq_sup hind hpr hr]
  have hpos := sup_generatorWeight_pos hind hpr hr
  congr 1
  · congr 1
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, _, h⟩
      exact ⟨hx, h⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, (generatorWeight_ne_zero_iff hind hpr hr hx).1 (by rw [h]; exact hpos.ne'), h⟩
  · congr 1
    ext x
    simp only [Finset.mem_filter]
    exact and_congr_right fun hx => (generatorWeight_ne_zero_iff hind hpr hr hx).symm

end Desingularization.WeakFactorization.Fans.ProjectionDesingularization
