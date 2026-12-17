import Mathlib

open AlgebraicGeometry CategoryTheory

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

theorem exists_generator_near_finite_primes {A : Type*} [CommRing A] (J : Ideal A) (S : Finset (Ideal A))
    (hS : ∀ p ∈ S, p.IsPrime)
    (hloc : ∀ p ∈ S, ∃ a ∈ J, ∃ h : A, h ∉ p ∧ ∀ j ∈ J, h * j ∈ Ideal.span {a}) :
    ∃ s ∈ J, ∃ g : A, (∀ p ∈ S, g ∉ p) ∧ ∀ j ∈ J, g * j ∈ Ideal.span {s} := by
  classical
  set Smax := S.filter (fun p => Maximal (· ∈ S) p) with hSmax
  have hmaxS : ∀ q ∈ Smax, q ∈ S := fun q hq => (Finset.mem_filter.1 hq).1
  have hmax : ∀ q ∈ Smax, Maximal (· ∈ S) q := fun q hq => (Finset.mem_filter.1 hq).2
  have hinc : ∀ p ∈ Smax, ∀ q ∈ Smax, q ≤ p → q = p := fun p hp q hq hqp =>
    (hmax q hq).eq_of_le (hmaxS p hp) hqp
  have hc : ∀ p ∈ Smax, ∃ c : A, (∀ q ∈ Smax, q ≠ p → c ∈ q) ∧ c ∉ p := by
    intro p hp
    have hnle : ¬ (Smax.erase p).inf id ≤ p := by
      intro hle
      obtain ⟨q, hq, hqp⟩ := ((hS p (hmaxS p hp)).inf_le').1 hle
      exact (Finset.mem_erase.1 hq).1 (hinc p hp q (Finset.mem_erase.1 hq).2 hqp)
    obtain ⟨c, hc, hcp⟩ := SetLike.not_le_iff_exists.1 hnle
    refine ⟨c, fun q hq hqp => ?_, hcp⟩
    exact (Finset.inf_le (f := id) (Finset.mem_erase.2 ⟨hqp, hq⟩)) hc
  choose! c hcq hcp using hc
  choose! a ha h hh hJ using hloc
  set s := ∑ p ∈ Smax, c p * a p with hs
  have hsJ : s ∈ J := J.sum_mem fun p hp => J.mul_mem_left _ (ha p (hmaxS p hp))
  set C := (Ideal.span {s}).colon (J : Set A) with hC
  have hCq : ∀ q ∈ Smax, ∃ t ∈ C, t ∉ q := by
    intro q hq
    have hqS := hmaxS q hq
    haveI := hS q hqS
    have hr : ∀ p ∈ Smax, ∃ r : A, h q * a p = a q * r := fun p hp =>
      Ideal.mem_span_singleton.1 (hJ q hqS (a p) (ha p (hmaxS p hp)))
    choose! r hr using hr
    set e := h q * c q + ∑ p ∈ Smax.erase q, c p * r p with he
    have hkey : h q * s = a q * e := by
      rw [hs, he, ← Finset.add_sum_erase Smax _ hq, mul_add, Finset.mul_sum, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun p hp => ?_
        rw [show h q * (c p * a p) = c p * (h q * a p) by ring, hr p (Finset.mem_of_mem_erase hp)]
        ring
    have heq : e ∉ q := by
      intro heq
      have hsum : ∑ p ∈ Smax.erase q, c p * r p ∈ q :=
        q.sum_mem fun p hp => q.mul_mem_right _ (hcq p (Finset.mem_of_mem_erase hp) q hq
          (Finset.ne_of_mem_erase hp).symm)
      have : h q * c q ∈ q := by
        have := q.sub_mem heq hsum
        rwa [he, add_sub_cancel_right] at this
      rcases (hS q hqS).mem_or_mem this with h1 | h1
      · exact hh q hqS h1
      · exact hcp q hq h1
    refine ⟨e * h q, ?_, fun ht => ?_⟩
    · rw [hC, Submodule.mem_colon]
      intro j hj
      obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton.1 (hJ q hqS j hj)
      rw [smul_eq_mul, mul_assoc, hr', ← mul_assoc, mul_comm e, ← hkey]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    · rcases (hS q hqS).mem_or_mem ht with h1 | h1
      · exact heq h1
      · exact hh q hqS h1
  have hav : ¬ ((C : Set A) ⊆ ⋃ i ∈ (↑Smax : Set (Ideal A)), ((id i : Ideal A) : Set A)) := by
    rw [Ideal.subset_union_prime (s := Smax) (f := id) ⊥ ⊥ (fun i hi _ _ => hS i (hmaxS i hi))]
    rintro ⟨q, hq, hle⟩
    obtain ⟨t, htC, htq⟩ := hCq q hq
    exact htq (hle htC)
  obtain ⟨g, hgC, hgU⟩ := Set.not_subset.1 hav
  refine ⟨s, hsJ, g, fun p hp hgp => ?_, fun j hj => ?_⟩
  · obtain ⟨q, hpq, hqmax⟩ := S.exists_le_maximal hp
    have hqS : q ∈ Smax := Finset.mem_filter.2 ⟨hqmax.prop, hqmax⟩
    exact hgU (Set.mem_iUnion₂.2 ⟨q, hqS, hpq hgp⟩)
  · have := (Submodule.mem_colon.1 hgC) j hj
    rwa [smul_eq_mul] at this

theorem mem_basicOpen_iff_primeIdealOf {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (x : X) (hx : x ∈ U)
    (a : Γ(X, U)) : x ∈ X.basicOpen a ↔ a ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have e : hU.fromSpec (hU.primeIdealOf ⟨x, hx⟩) = x := hU.fromSpec_primeIdealOf ⟨x, hx⟩
  have key : hU.fromSpec (hU.primeIdealOf ⟨x, hx⟩) ∈ X.basicOpen a ↔ a ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    show hU.primeIdealOf ⟨x, hx⟩ ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen a ↔ _
    rw [hU.fromSpec_preimage_basicOpen]
    rfl
  rwa [e] at key

theorem exists_localGenerator_of_principal {X : Scheme.{u}} [IsLocallyNoetherian X] (I : X.IdealSheafData) (U : X.affineOpens) (x : X)
    (hxU : x ∈ U.1) (V : X.affineOpens) (f : Γ(X, V.1)) (hxV : x ∈ V.1) (hV : I.ideal V = Ideal.span {f}) :
    ∃ a ∈ I.ideal U, ∃ h : Γ(X, U.1), h ∉ (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal ∧
      ∀ j ∈ I.ideal U, h * j ∈ Ideal.span {a} := by
  classical
  haveI : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨f1, g1, hfg, hxf⟩ := exists_basicOpen_le_affine_inter U.2 V.2 x ⟨hxU, hxV⟩
  haveI hloc : IsLocalization.Away f1 Γ(X, X.basicOpen f1) := U.2.isLocalization_basicOpen f1
  have hWV : X.affineBasicOpen f1 ≤ V := by
    intro y hy
    have hy' : y ∈ X.basicOpen f1 := hy
    rw [hfg] at hy'
    exact X.basicOpen_le g1 hy'
  have hJW : (I.ideal U).map (algebraMap Γ(X, U.1) Γ(X, X.basicOpen f1)) =
      Ideal.span {(X.presheaf.map (homOfLE hWV).op).hom f} := by
    have e1 := I.map_ideal (X.affineBasicOpen_le f1)
    have e2 := I.map_ideal hWV
    rw [hV, Ideal.map_span, Set.image_singleton] at e2
    exact e1.trans e2.symm
  set b := (X.presheaf.map (homOfLE hWV).op).hom f with hb
  have hbJ : b ∈ (I.ideal U).map (algebraMap Γ(X, U.1) Γ(X, X.basicOpen f1)) := by
    rw [hJW]; exact Ideal.subset_span rfl
  obtain ⟨⟨⟨a, haJ⟩, m⟩, hm⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f1) _).1 hbJ
  simp only at hm
  have hspan : (I.ideal U).map (algebraMap Γ(X, U.1) Γ(X, X.basicOpen f1)) =
      (Ideal.span {a}).map (algebraMap Γ(X, U.1) Γ(X, X.basicOpen f1)) := by
    rw [hJW, Ideal.map_span, Set.image_singleton, ← hm,
      Ideal.span_singleton_mul_right_unit (IsLocalization.map_units _ m)]
  have hpx : ∀ n : Submonoid.powers f1, (n : Γ(X, U.1)) ∉ (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal := by
    rintro ⟨n, k, rfl⟩ hn
    exact (mem_basicOpen_iff_primeIdealOf U.2 x hxU f1).1 hxf
      ((U.2.primeIdealOf ⟨x, hxU⟩).isPrime.mem_of_pow_mem k hn)
  have hgen : ∀ j ∈ I.ideal U, ∃ n : Submonoid.powers f1, (n : Γ(X, U.1)) * j ∈ Ideal.span {a} := by
    intro j hj
    have hjm : algebraMap Γ(X, U.1) Γ(X, X.basicOpen f1) j ∈
        (Ideal.span {a}).map (algebraMap Γ(X, U.1) Γ(X, X.basicOpen f1)) := by
      rw [← hspan]; exact Ideal.mem_map_of_mem _ hj
    obtain ⟨⟨⟨y, hy⟩, m'⟩, hm'⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f1) _).1 hjm
    simp only at hm'
    rw [← map_mul] at hm'
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f1) _).1 hm'
    refine ⟨c * m', ?_⟩
    rw [Submonoid.coe_mul, mul_assoc, mul_comm (m' : Γ(X, U.1)) j, hc]
    exact Ideal.mul_mem_left _ _ hy
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian (I.ideal U) : (I.ideal U).FG)
  have hGJ : ∀ j ∈ (G : Set Γ(X, U.1)), j ∈ I.ideal U := fun j hj => by
    rw [← hG]; exact Submodule.subset_span hj
  choose! n hn using fun j (hj : j ∈ (G : Set Γ(X, U.1))) => hgen j (hGJ j hj)
  refine ⟨a, haJ, ∏ j ∈ G, (n j : Γ(X, U.1)), ?_, ?_⟩
  · have hmem : (∏ j ∈ G, (n j : Γ(X, U.1))) ∈ Submonoid.powers f1 :=
      Submonoid.prod_mem _ fun j _ => (n j).2
    exact hpx ⟨_, hmem⟩
  · have hle : I.ideal U ≤ (Ideal.span {a}).colon ({∏ j ∈ G, (n j : Γ(X, U.1))} : Set Γ(X, U.1)) := by
      rw [← hG, Submodule.span_le]
      intro j hj
      rw [SetLike.mem_coe, Submodule.mem_colon]
      intro t ht
      rw [Set.mem_singleton_iff] at ht
      rw [ht, smul_eq_mul, ← Finset.prod_erase_mul _ _ hj]
      have e : j * ((∏ x ∈ G.erase j, (n x : Γ(X, U.1))) * (n j : Γ(X, U.1))) =
          (∏ x ∈ G.erase j, (n x : Γ(X, U.1))) * ((n j : Γ(X, U.1)) * j) := by ring
      rw [e]
      exact Ideal.mul_mem_left _ _ (hn j hj)
    intro j hj
    have := (Submodule.mem_colon.1 (hle hj)) _ (Set.mem_singleton _)
    rwa [smul_eq_mul, mul_comm] at this

theorem exists_basicOpen_principal_of_locallyPrincipal {X : Scheme.{u}} [IsLocallyNoetherian X] (I : X.IdealSheafData)
    (hI : ∀ x : X, ∃ (V : X.affineOpens) (f : Γ(X, V.1)), x ∈ V.1 ∧ I.ideal V = Ideal.span {f})
    (U : X.affineOpens) (T : Set X) (hT : T.Finite) (hTU : T ⊆ U.1) :
    ∃ g : Γ(X, U.1), T ⊆ X.basicOpen g ∧ ∃ s, I.ideal (X.affineBasicOpen g) = Ideal.span {s} := by
  classical
  let pr : X → Ideal Γ(X, U.1) := fun x => if hx : x ∈ U.1 then (U.2.primeIdealOf ⟨x, hx⟩).asIdeal else ⊤
  have hpr : ∀ x (hx : x ∈ U.1), pr x = (U.2.primeIdealOf ⟨x, hx⟩).asIdeal := fun x hx => dif_pos hx
  set S := hT.toFinset.image pr with hSdef
  have hSmem : ∀ p ∈ S, ∃ x ∈ T, pr x = p := fun p hp => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨x, hT.mem_toFinset.1 hx, rfl⟩
  have hS : ∀ p ∈ S, p.IsPrime := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := hSmem p hp
    rw [hpr x (hTU hx)]
    exact (U.2.primeIdealOf ⟨x, hTU hx⟩).isPrime
  have hloc : ∀ p ∈ S, ∃ a ∈ I.ideal U, ∃ h : Γ(X, U.1), h ∉ p ∧ ∀ j ∈ I.ideal U, h * j ∈ Ideal.span {a} := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := hSmem p hp
    obtain ⟨V, f, hxV, hV⟩ := hI x
    rw [hpr x (hTU hx)]
    exact exists_localGenerator_of_principal I U x (hTU hx) V f hxV hV
  obtain ⟨s, hsJ, g, hgS, hgJ⟩ := exists_generator_near_finite_primes (I.ideal U) S hS hloc
  haveI hloc' : IsLocalization.Away g Γ(X, X.basicOpen g) := U.2.isLocalization_basicOpen g
  have key : (I.ideal U).map (algebraMap Γ(X, U.1) Γ(X, X.basicOpen g)) =
      Ideal.span {algebraMap Γ(X, U.1) Γ(X, X.basicOpen g) s} := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro j hj
      rw [Ideal.mem_comap]
      have hu : IsUnit (algebraMap Γ(X, U.1) Γ(X, X.basicOpen g) g) := IsLocalization.Away.algebraMap_isUnit g
      rw [← Ideal.unit_mul_mem_iff_mem _ hu, ← map_mul]
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 (hgJ j hj)
      rw [hr, map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_map_of_mem _ hsJ
  refine ⟨g, fun x hx => ?_, algebraMap Γ(X, U.1) Γ(X, X.basicOpen g) s, ?_⟩
  · show x ∈ X.basicOpen g
    rw [mem_basicOpen_iff_primeIdealOf U.2 x (hTU hx), ← hpr x (hTU hx)]
    exact hgS _ (Finset.mem_image_of_mem _ (hT.mem_toFinset.2 hx))
  · rw [← I.map_ideal (X.affineBasicOpen_le g)]
    exact key

theorem exists_affine_principal_of_locallyPrincipal_list {X : Scheme.{u}} [IsLocallyNoetherian X] (L : List X.IdealSheafData) :
    (∀ I ∈ L, ∀ x : X, ∃ (V : X.affineOpens) (f : Γ(X, V.1)), x ∈ V.1 ∧ I.ideal V = Ideal.span {f}) →
    ∀ (U : X.affineOpens) (T : Set X), T.Finite → T ⊆ U.1 →
    ∃ U' : X.affineOpens, T ⊆ U'.1 ∧ U' ≤ U ∧ ∀ I ∈ L, ∃ s : Γ(X, U'.1), I.ideal U' = Ideal.span {s} := by
  induction L with
  | nil =>
    intro _ U T _ hTU
    exact ⟨U, hTU, le_rfl, by simp⟩
  | cons I L ih =>
    intro hL U T hT hTU
    obtain ⟨g, hTg, s, hs⟩ := exists_basicOpen_principal_of_locallyPrincipal I (hL I List.mem_cons_self) U T hT hTU
    obtain ⟨U', hTU', hU'le, hU'⟩ := ih (fun J hJ => hL J (List.mem_cons_of_mem _ hJ))
      (X.affineBasicOpen g) T hT hTg
    refine ⟨U', hTU', hU'le.trans (X.affineBasicOpen_le g), ?_⟩
    intro J hJ
    rcases List.mem_cons.1 hJ with rfl | hJ
    · exact ⟨_, by rw [← J.map_ideal hU'le, hs, Ideal.map_span, Set.image_singleton]⟩
    · exact hU' J hJ

end Foliation.AllRanks.Global.Assembly
