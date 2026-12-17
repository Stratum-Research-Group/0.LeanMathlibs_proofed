import Desingularization.WeakFactorization.Fans.ProjectionDesingularizationProperties
import Desingularization.WeakFactorization.Fans.PrimitiveVectors
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.ProjectionDesingularization
open Desingularization.WeakFactorization

variable {m : ℕ}

noncomputable abbrev projPrimitive (u : Fin (m + 1) → ℤ) : Fin m → ℚ := toRatVec (primitivePart (projInt u))

noncomputable abbrev projScale (u : Fin (m + 1) → ℤ) : ℚ := ((Finset.univ.gcd (projInt u) : ℤ) : ℚ)

theorem projScale_pos {u : Fin (m + 1) → ℤ} (h : projInt u ≠ 0) : 0 < projScale u := by
  have hg : 0 < Finset.univ.gcd (projInt u) := gcd_pos_of_ne_zero h
  show (0 : ℚ) < ((Finset.univ.gcd (projInt u) : ℤ) : ℚ)
  exact_mod_cast hg

theorem projRat_eq_projScale_smul (u : Fin (m + 1) → ℤ) : projRat (toRatVec u) = projScale u • projPrimitive u := by
  funext i
  show ((u i.castSucc : ℤ) : ℚ) = ((Finset.univ.gcd (projInt u) : ℤ) : ℚ) * ((projInt u i / Finset.univ.gcd (projInt u) : ℤ) : ℚ)
  rw [← Int.cast_mul, Int.mul_ediv_cancel' (Finset.gcd_dvd (Finset.mem_univ i))]
  rfl

theorem projRat_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℚ) (y : ι → Fin (m + 1) → ℚ) :
    projRat (∑ i ∈ s, c i • y i) = ∑ i ∈ s, c i • projRat (y i) := by
  funext j
  show (∑ i ∈ s, c i • y i) j.castSucc = (∑ i ∈ s, c i • projRat (y i)) j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

theorem eq_heightCoord_smul_vertical {x : Fin (m + 1) → ℚ} (hp : projRat x = 0) : x = heightCoord x • vertical := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [heightCoord, vertical]
  · have h : x j.castSucc = 0 := congrFun hp j
    simp [vertical, h, Fin.castSucc_ne_last]

private theorem coeff_zero_attach {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℚ V] {κ : Finset ι}
    {v : ι → V} (hind : LinearIndependent ℚ (fun u : (κ : Set ι) => v u)) {c : ι → ℚ}
    (hc : ∑ u ∈ κ, c u • v u = 0) : ∀ u ∈ κ, c u = 0 := by
  intro u hu
  have key := linearIndependent_iff'.mp hind κ.attach (fun x => c x.1) ?_ ⟨u, hu⟩ (Finset.mem_attach _ _)
  · exact key
  · refine Eq.trans ?_ hc
    exact Finset.sum_attach κ (fun x => c x • v x)

theorem coeff_eq_zero_of_sum_eq_zero {d : ℕ} {κ : Finset (Fin d → ℤ)}
    (hind : LinearIndependent ℚ (fun u : (κ : Set (Fin d → ℤ)) => toRatVec (u : Fin d → ℤ)))
    {c : (Fin d → ℤ) → ℚ} (hc : ∑ u ∈ κ, c u • toRatVec u = 0) : ∀ u ∈ κ, c u = 0 := by
  exact coeff_zero_attach (v := toRatVec) hind hc

theorem _root_.Desingularization.WeakFactorization.Fans.ProjectionDesingularization.projInt_ne_zero_of_convex {S : SimplicialFan (m + 1)} (hc : HasStronglyConvexProjection S) {κ : Finset (Fin (m + 1) → ℤ)} (hκ : κ ∈ S.cones)
    {u : Fin (m + 1) → ℤ} (hu : u ∈ κ) : projInt u ≠ 0 := by
  intro h0
  have hx : toRatVec u ∈ rationalCone κ := by
    refine Exists.intro (fun v => if v = u then 1 else 0) (And.intro (fun v => ?_) ?_)
    · show (0 : ℚ) ≤ if v = u then 1 else 0
      split_ifs <;> norm_num
    · simp [ite_smul, hu]
      rfl
  have hy : (0 : Fin (m + 1) → ℚ) ∈ rationalCone κ := by
    refine Exists.intro (fun _ => 0) (And.intro (fun _ => le_refl _) ?_)
    simp
  have hp : projRat (toRatVec u) = -projRat (0 : Fin (m + 1) → ℚ) := by
    funext i
    have hi : u i.castSucc = 0 := congrFun h0 i
    show ((u i.castSucc : ℤ) : ℚ) = -((0 : Fin (m + 1) → ℚ) i.castSucc)
    simp [hi]
  have hx0 : toRatVec u = 0 := (hc κ hκ (toRatVec u) hx 0 hy hp).1
  have hu0 : u = 0 := by
    funext i
    have := congrFun hx0 i
    simpa [toRatVec] using this
  have hprim : Finset.univ.gcd u = 1 := S.isPrimitive κ hκ u hu
  have hz : Finset.univ.gcd (0 : Fin (m + 1) → ℤ) = 0 := Finset.gcd_eq_zero_iff.mpr (fun _ _ => rfl)
  rw [hu0, hz] at hprim
  exact zero_ne_one hprim

theorem relation_unique {κ : Finset (Fin (m + 1) → ℤ)}
    (hind : LinearIndependent ℚ (fun u : (κ : Set (Fin (m + 1) → ℤ)) => toRatVec (u : Fin (m + 1) → ℤ)))
    (hpr : ∀ u ∈ κ, projInt u ≠ 0) {r r' : (Fin (m + 1) → ℤ) → ℚ} (hr : IsProjectedRelation κ r)
    (hr' : ∑ u ∈ κ, r' u • toRatVec (primitivePart (projInt u)) = 0) : ∃ t : ℚ, ∀ u ∈ κ, r' u = t * r u := by
  have key : ∀ a : (Fin (m + 1) → ℤ) → ℚ, ∑ u ∈ κ, a u • toRatVec (primitivePart (projInt u)) = 0 →
      projRat (∑ u ∈ κ, (a u / projScale u) • toRatVec u) = 0 := by
    intro a ha
    refine (projRat_sum_smul κ (fun u => a u / projScale u) (fun u => toRatVec u)).trans ?_
    refine (Finset.sum_congr rfl (fun u hu => ?_)).trans ha
    have hs : projScale u ≠ 0 := (projScale_pos (hpr u hu)).ne'
    show (a u / projScale u) • projRat (toRatVec u) = a u • toRatVec (primitivePart (projInt u))
    rw [projRat_eq_projScale_smul, smul_smul, div_mul_cancel₀ _ hs]
  obtain ⟨u₀, hu₀, hr₀⟩ := hr.1
  obtain ⟨h, hXh⟩ : ∃ h : ℚ, ∑ u ∈ κ, (r u / projScale u) • toRatVec u = h • vertical :=
    ⟨_, eq_heightCoord_smul_vertical (key r hr.2)⟩
  obtain ⟨h', hXh'⟩ : ∃ h : ℚ, ∑ u ∈ κ, (r' u / projScale u) • toRatVec u = h • vertical :=
    ⟨_, eq_heightCoord_smul_vertical (key r' hr')⟩
  have hh : h ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hXh
    have h1 : r u₀ / projScale u₀ = 0 := coeff_eq_zero_of_sum_eq_zero hind hXh u₀ hu₀
    exact hr₀ ((div_eq_zero_iff.mp h1).resolve_right (projScale_pos (hpr u₀ hu₀)).ne')
  refine ⟨h' / h, fun u hu => ?_⟩
  have hsum : ∑ u ∈ κ, ((r' u - h' / h * r u) / projScale u) • toRatVec u = 0 := by
    have e : ∑ u ∈ κ, ((r' u - h' / h * r u) / projScale u) • toRatVec u =
        ∑ u ∈ κ, (r' u / projScale u) • toRatVec u - (h' / h) • ∑ u ∈ κ, (r u / projScale u) • toRatVec u := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [smul_smul, ← sub_smul]
      congr 1
      ring
    rw [e, hXh, hXh', smul_smul, ← sub_smul, div_mul_cancel₀ _ hh, sub_self, zero_smul]
  have h2 : (r' u - h' / h * r u) / projScale u = 0 := coeff_eq_zero_of_sum_eq_zero hind hsum u hu
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp h2).resolve_right (projScale_pos (hpr u hu)).ne')

theorem exists_relation {θ : Finset (Fin (m + 1) → ℤ)} (h : ¬ ProjectionIndependent θ) (hpr : ∀ u ∈ θ, projInt u ≠ 0) :
    ∃ r : (Fin (m + 1) → ℤ) → ℚ, IsProjectedRelation θ r ∧ ∀ u ∉ θ, r u = 0 := by
  have h' : ¬ LinearIndependent ℚ (fun v : (θ : Set (Fin (m + 1) → ℤ)) => projRat (toRatVec (v : Fin (m + 1) → ℤ))) := h
  rw [not_linearIndependent_iff] at h'
  obtain ⟨s, g, hg, i₀, hi₀, hgi₀⟩ := h'
  let r : (Fin (m + 1) → ℤ) → ℚ := fun u =>
    if hu : u ∈ θ then (if (⟨u, hu⟩ : (θ : Set (Fin (m + 1) → ℤ))) ∈ s then g ⟨u, hu⟩ * projScale u else 0) else 0
  have hr_in : ∀ i ∈ s, r i.1 = g i * projScale i.1 := by
    intro i hi
    have hi2 : i.1 ∈ θ := i.2
    show (if hu : i.1 ∈ θ then (if (⟨i.1, hu⟩ : (θ : Set (Fin (m + 1) → ℤ))) ∈ s then g ⟨i.1, hu⟩ * projScale i.1 else 0) else 0) = _
    rw [dif_pos hi2, if_pos (show (⟨i.1, hi2⟩ : (θ : Set (Fin (m + 1) → ℤ))) ∈ s from hi)]
  have hr_out : ∀ u, u ∉ s.map (Function.Embedding.subtype _) → r u = 0 := by
    intro u hu
    show (if hu : u ∈ θ then (if (⟨u, hu⟩ : (θ : Set (Fin (m + 1) → ℤ))) ∈ s then g ⟨u, hu⟩ * projScale u else 0) else 0) = 0
    split_ifs with h1 h2
    · exact absurd (Finset.mem_map.mpr ⟨(⟨u, h1⟩ : (θ : Set (Fin (m + 1) → ℤ))), h2, rfl⟩) hu
    · rfl
    · rfl
  have hsub : s.map (Function.Embedding.subtype _) ⊆ θ := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    exact i.2
  refine ⟨r, ?_, fun u hu => ?_⟩
  · show (∃ u ∈ θ, r u ≠ 0) ∧ ∑ u ∈ θ, r u • toRatVec (primitivePart (projInt u)) = 0
    refine ⟨?_, ?_⟩
    · refine ⟨i₀.1, i₀.2, ?_⟩
      rw [hr_in i₀ hi₀]
      exact mul_ne_zero hgi₀ (projScale_pos (hpr _ i₀.2)).ne'
    · have hzero : ∀ u ∈ θ, u ∉ s.map (Function.Embedding.subtype _) →
          r u • toRatVec (primitivePart (projInt u)) = 0 := fun u _ hu => by rw [hr_out u hu, zero_smul]
      rw [← Finset.sum_subset hsub hzero, Finset.sum_map]
      refine (Finset.sum_congr rfl (fun i hi => ?_)).trans hg
      show r i.1 • toRatVec (primitivePart (projInt i.1)) = g i • projRat (toRatVec i.1)
      rw [hr_in i hi, projRat_eq_projScale_smul, smul_smul]
  · show (if h : u ∈ θ then _ else _) = 0
    rw [dif_neg hu]

private theorem projRat_toRatVec_eq_zero {u : Fin (m + 1) → ℤ} (h : projInt u = 0) :
    projRat (toRatVec u) = 0 := by
  funext i
  have hi : u i.castSucc = 0 := congrFun h i
  show ((u i.castSucc : ℤ) : ℚ) = 0
  rw [hi]
  simp

private theorem coeff_zero_of_indep {θ : Finset (Fin (m + 1) → ℤ)} (hind : ProjectionIndependent θ)
    {r : (Fin (m + 1) → ℤ) → ℚ} (hr : ∑ u ∈ θ, r u • toRatVec (primitivePart (projInt u)) = 0) :
    ∀ u ∈ θ, r u = 0 := by
  have hind' : LinearIndependent ℚ (fun v : (θ : Set (Fin (m + 1) → ℤ)) => projRat (toRatVec (v : Fin (m + 1) → ℤ))) := hind
  have hpr : ∀ u ∈ θ, projInt u ≠ 0 := by
    intro u hu h0
    exact LinearIndependent.ne_zero (⟨u, hu⟩ : (θ : Set (Fin (m + 1) → ℤ))) hind' (projRat_toRatVec_eq_zero h0)
  have hsum : ∑ u ∈ θ, (r u / projScale u) • projRat (toRatVec u) = 0 := by
    refine (Finset.sum_congr rfl (fun u hu => ?_)).trans hr
    rw [projRat_eq_projScale_smul, smul_smul, div_mul_cancel₀ _ (projScale_pos (hpr u hu)).ne']
  intro u hu
  have h1 : r u / projScale u = 0 := coeff_zero_attach (v := fun u => projRat (toRatVec u)) hind' hsum u hu
  exact (div_eq_zero_iff.mp h1).resolve_right (projScale_pos (hpr u hu)).ne'

theorem relation_ne_zero_of_circuit {θ : Finset (Fin (m + 1) → ℤ)} (hθ : IsProjectedCircuit θ) {r : (Fin (m + 1) → ℤ) → ℚ} (hr : IsProjectedRelation θ r) :
    ∀ u ∈ θ, r u ≠ 0 := by
  intro u₁ hu₁ h0
  obtain ⟨u₀, hu₀, hr₀⟩ := hr.1
  have hind := hθ.2 _ (Finset.erase_ssubset hu₁)
  have hsum : ∑ u ∈ θ.erase u₁, r u • toRatVec (primitivePart (projInt u)) = 0 := by
    have e := hr.2
    rw [← Finset.add_sum_erase θ _ hu₁, h0, zero_smul, zero_add] at e
    exact e
  have hne : u₀ ≠ u₁ := by
    rintro rfl
    exact hr₀ h0
  exact hr₀ (coeff_zero_of_indep hind hsum u₀ (Finset.mem_erase.mpr ⟨hne, hu₀⟩))

theorem exists_circuit_subset {κ : Finset (Fin (m + 1) → ℤ)} (h : ¬ ProjectionIndependent κ) : ∃ θ ⊆ κ, IsProjectedCircuit θ := by
  obtain ⟨θ, hθP, hmin⟩ := Finset.exists_min_image (κ.powerset.filter (fun θ => ¬ ProjectionIndependent θ))
    Finset.card ⟨κ, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self κ, h⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hθP
  refine ⟨θ, hθP.1, ?_⟩
  refine And.intro hθP.2 (fun θ' hθ' => ?_)
  by_contra hni
  have hle := hmin θ' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hθ'.1.trans hθP.1), hni⟩)
  exact absurd (Finset.card_lt_card hθ') (not_lt.mpr hle)

theorem _root_.Desingularization.WeakFactorization.Fans.ProjectionDesingularization.isRelation_extend_by_zero {θ κ : Finset (Fin (m + 1) → ℤ)} (hsub : θ ⊆ κ) {r : (Fin (m + 1) → ℤ) → ℚ} (hr : IsProjectedRelation θ r) :
    IsProjectedRelation κ (fun u => if u ∈ θ then r u else 0) := by
  refine And.intro ?_ ?_
  · obtain ⟨u₀, hu₀, hr₀⟩ := hr.1
    refine ⟨u₀, hsub hu₀, ?_⟩
    show (if u₀ ∈ θ then r u₀ else 0) ≠ 0
    rw [if_pos hu₀]
    exact hr₀
  · have e : ∑ u ∈ θ, (if u ∈ θ then r u else 0) • toRatVec (primitivePart (projInt u)) =
        ∑ u ∈ κ, (if u ∈ θ then r u else 0) • toRatVec (primitivePart (projInt u)) :=
      Finset.sum_subset hsub (fun u _ hu => by rw [if_neg hu, zero_smul])
    show ∑ u ∈ κ, (if u ∈ θ then r u else 0) • toRatVec (primitivePart (projInt u)) = 0
    rw [← e]
    exact (Finset.sum_congr rfl (fun u hu => by rw [if_pos hu])).trans hr.2

theorem isCodefinite_mono {η η' τ : Finset (Fin (m + 1) → ℤ)} (hsub : η ⊆ η') (h : IsCodefinite η' τ) (hτ : τ ⊆ η) :
    IsCodefinite η τ := by
  obtain ⟨_, hind, hrel⟩ := h
  refine And.intro hτ (And.intro hind (fun r hr hpn => ?_))
  apply hrel _ (isRelation_extend_by_zero hsub hr)
  obtain ⟨⟨u, hu, hpos⟩, ⟨v, hv, hneg⟩⟩ := hpn
  exact ⟨⟨u, hu, by simpa [hτ hu] using hpos⟩, ⟨v, hv, by simpa [hτ hv] using hneg⟩⟩

theorem isCodefinite_of_common_circuit {S : SimplicialFan (m + 1)} (hc : HasStronglyConvexProjection S) {η η₀ θ τ : Finset (Fin (m + 1) → ℤ)}
    (hη : η ∈ S.cones) (hη₀ : η₀ ∈ S.cones) (hθ : IsProjectedCircuit θ) (h1 : θ ⊆ η) (h2 : θ ⊆ η₀) (hτ : τ ⊆ η)
    (h0 : IsCodefinite η₀ τ) : IsCodefinite η τ := by
  obtain ⟨_, hτind, hτrel⟩ := h0
  have hprθ : ∀ u ∈ θ, projInt u ≠ 0 := fun u hu => projInt_ne_zero_of_convex hc hη (h1 hu)
  obtain ⟨rθ, hrθ, -⟩ := exists_relation hθ.1 hprθ
  obtain ⟨A, hA⟩ : ∃ A : (Fin (m + 1) → ℤ) → ℚ, A = fun u => if u ∈ θ then rθ u else 0 := ⟨_, rfl⟩
  have hrη := isRelation_extend_by_zero h1 hrθ
  have hrη₀ := isRelation_extend_by_zero h2 hrθ
  rw [← hA] at hrη hrη₀
  refine And.intro hτ (And.intro hτind (fun r hr hpn => ?_))
  obtain ⟨t, ht⟩ := relation_unique (S.linearIndependent η hη)
    (fun u hu => projInt_ne_zero_of_convex hc hη hu) hrη hr.2
  obtain ⟨⟨u, hu, hpos⟩, ⟨v, hv, hneg⟩⟩ := hpn
  rw [ht u (hτ hu)] at hpos
  rw [ht v (hτ hv)] at hneg
  apply hτrel A hrη₀
  rcases lt_trichotomy t 0 with htn | htz | htp
  · exact ⟨⟨v, hv, by nlinarith⟩, ⟨u, hu, by nlinarith⟩⟩
  · rw [htz, zero_mul] at hpos
    exact absurd hpos (lt_irrefl 0)
  · exact ⟨⟨u, hu, by nlinarith⟩, ⟨v, hv, by nlinarith⟩⟩

theorem two_lt_card_of_circuit {S : SimplicialFan (m + 1)} (hc : HasStronglyConvexProjection S) {η θ τ : Finset (Fin (m + 1) → ℤ)} (hη : η ∈ S.cones)
    (hθ : IsProjectedCircuit θ) (hθη : θ ⊆ η) (hτ : τ ⊆ η) (hτi : ProjectionIndependent τ) (hn : ¬ IsCodefinite η τ) : 2 < θ.card := by
  obtain ⟨r, hr, hpn⟩ : ∃ r, IsProjectedRelation η r ∧ ((∃ u ∈ τ, 0 < r u) ∧ ∃ u ∈ τ, r u < 0) := by
    by_contra hcon
    exact hn (And.intro hτ (And.intro hτi (fun r hr hpn => hcon ⟨r, hr, hpn⟩)))
  have hprθ : ∀ u ∈ θ, projInt u ≠ 0 := fun u hu => projInt_ne_zero_of_convex hc hη (hθη hu)
  obtain ⟨rθ, hrθ, -⟩ := exists_relation hθ.1 hprθ
  obtain ⟨A, hA⟩ : ∃ A : (Fin (m + 1) → ℤ) → ℚ, A = fun u => if u ∈ θ then rθ u else 0 := ⟨_, rfl⟩
  have hAu : ∀ u, A u = if u ∈ θ then rθ u else 0 := fun u => by rw [hA]
  have hrη := isRelation_extend_by_zero hθη hrθ
  rw [← hA] at hrη
  obtain ⟨t, ht⟩ := relation_unique (S.linearIndependent η hη)
    (fun u hu => projInt_ne_zero_of_convex hc hη hu) hrη hr.2
  obtain ⟨⟨u, hu, hpos⟩, ⟨v, hv, hneg⟩⟩ := hpn
  have huθ : u ∈ θ := by
    by_contra h'
    have hp := hpos
    rw [ht u (hτ hu), hAu, if_neg h', mul_zero] at hp
    exact lt_irrefl 0 hp
  have hvθ : v ∈ θ := by
    by_contra h'
    have hq := hneg
    rw [ht v (hτ hv), hAu, if_neg h', mul_zero] at hq
    exact lt_irrefl 0 hq
  have huv : u ≠ v := by
    rintro rfl
    linarith
  by_contra hle
  have hle' : θ.card ≤ 2 := not_lt.mp hle
  have hsub2 : ({u, v} : Finset (Fin (m + 1) → ℤ)) ⊆ θ := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · rw [hx]; exact huθ
    · rw [Finset.mem_singleton.mp hx]; exact hvθ
  have hcard2 : ({u, v} : Finset (Fin (m + 1) → ℤ)).card = 2 := Finset.card_pair huv
  have hθeq : ({u, v} : Finset (Fin (m + 1) → ℤ)) = θ :=
    Finset.eq_of_subset_of_card_le hsub2 (by rw [hcard2]; exact hle')
  have hθτ : θ ⊆ τ := by
    rw [← hθeq]
    intro x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · rw [hx]; exact hu
    · rw [Finset.mem_singleton.mp hx]; exact hv
  have hzero : ∀ x ∈ η, x ∉ τ → r x • toRatVec (primitivePart (projInt x)) = 0 := by
    intro x hx hxτ
    have hxθ : x ∉ θ := fun h => hxτ (hθτ h)
    rw [ht x hx, hAu, if_neg hxθ, mul_zero, zero_smul]
  have hsumτ : ∑ x ∈ τ, r x • toRatVec (primitivePart (projInt x)) = 0 := by
    rw [Finset.sum_subset hτ hzero]
    exact hr.2
  have h0 := coeff_zero_of_indep hτi hsumτ u hu
  linarith

end Desingularization.WeakFactorization.Fans.ProjectionDesingularization
