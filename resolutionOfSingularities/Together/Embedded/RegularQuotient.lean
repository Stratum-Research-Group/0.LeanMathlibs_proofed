import Mathlib
import Together.Embedded.GoodPoints
import Together.Embedded.ELeaves

universe u

namespace Together.Embedded.RegularQuotient

open IsLocalRing Desingularization Together.Embedded.GoodPoints

theorem exists_fin_span_eq {R : Type*} [CommRing R] (J : Ideal R) (hJ : J.FG) :
    ∃ (r : ℕ) (h : Fin r → R), Ideal.span (Set.range h) = J := by
  classical
  obtain ⟨s, hs⟩ := hJ
  refine ⟨s.card, fun j => (s.equivFin.symm j : R), ?_⟩
  rw [← hs]
  congr 1
  ext a
  constructor
  · rintro ⟨j, rfl⟩
    exact (s.equivFin.symm j).2
  · intro ha
    exact ⟨s.equivFin ⟨a, ha⟩, by simp⟩

theorem exists_fin_spanFinrank_span_eq {R : Type*} [CommRing R] (J : Ideal R) (hJ : J.FG) :
    ∃ h : Fin J.spanFinrank → R, Ideal.span (Set.range h) = J := by
  classical
  obtain ⟨s, hs_card, hs⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hJ
  refine ⟨fun j => (s.equivFin.symm (Fin.cast hs_card.symm j) : R), Eq.trans ?_ hs⟩
  show Submodule.span R _ = Submodule.span R _
  congr 1
  ext a
  constructor
  · rintro ⟨j, rfl⟩
    exact (s.equivFin.symm _).2
  · intro ha
    refine ⟨Fin.cast hs_card (s.equivFin ⟨a, ha⟩), ?_⟩
    simp

theorem regularQuotientIdealIsParameterPart : RegularQuotientIdealIsParameterPart.{u} := by
  intro R _ _ I hI hR hRI
  classical
  have := hR
  have := hRI
  set n := (maximalIdeal R).spanFinrank with hn
  set d := (maximalIdeal (R ⧸ I)).spanFinrank with hd
  have hdimR : ringKrullDim R = n := hR.spanFinrank_maximalIdeal.symm
  have hdimRI : ringKrullDim (R ⧸ I) = d := hRI.spanFinrank_maximalIdeal.symm

  obtain ⟨wbar, hwbar⟩ := exists_fin_spanFinrank_span_eq (maximalIdeal (R ⧸ I))
    (maximalIdeal (R ⧸ I)).fg_of_isNoetherianRing
  choose w hw using fun j => Ideal.Quotient.mk_surjective (I := I) (wbar j)
  have hwm : ∀ j, w j ∈ maximalIdeal R := by
    intro j
    have hmem : Ideal.Quotient.mk I (w j) ∈ maximalIdeal (R ⧸ I) := by
      rw [hw j, ← hwbar]
      exact Ideal.subset_span ⟨j, rfl⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmem ⊢
    exact fun hu => hmem (hu.map _)
  have hIm : I ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal hI

  obtain ⟨r, h, hh⟩ := exists_fin_span_eq I (IsNoetherian.noetherian I)
  have hhI : ∀ k, h k ∈ I := fun k => hh ▸ Ideal.subset_span ⟨k, rfl⟩

  have hmax : Ideal.span (Set.range h ∪ Set.range w) = maximalIdeal R := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ (⟨k, rfl⟩ | ⟨j, rfl⟩)
      · exact hIm (hhI k)
      · exact hwm j
    · intro a ha
      have hma : Ideal.Quotient.mk I a ∈ maximalIdeal (R ⧸ I) := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
        intro hu
        exact ha ((IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).map_nonunit _ hu)
      have hmap : (Ideal.span (Set.range w)).map (Ideal.Quotient.mk I) = maximalIdeal (R ⧸ I) := by
        rw [Ideal.map_span, ← Set.range_comp]
        have hcomp : (⇑(Ideal.Quotient.mk I) ∘ w) = wbar := funext hw
        rw [hcomp, hwbar]
      rw [← hmap, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hma
      obtain ⟨b, hb, hab⟩ := hma
      have hab' : a - b ∈ I := by
        rw [← Ideal.Quotient.eq]
        exact hab.symm
      rw [← hh] at hab'
      have : a = (a - b) + b := by ring
      rw [this, Ideal.span_union]
      exact add_mem (Ideal.mem_sup_left hab') (Ideal.mem_sup_right hb)

  let P : Finset (Fin r) → Prop := fun τ =>
    Ideal.span ((h '' (τ : Set (Fin r))) ∪ Set.range w) = maximalIdeal R
  have hPuniv : P Finset.univ := by
    simp only [P, Finset.coe_univ, Set.image_univ]
    exact hmax
  obtain ⟨τ, hτmem, hτmin⟩ := Finset.exists_min_image
    ((Finset.univ : Finset (Finset (Fin r))).filter P) Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPuniv⟩⟩
  have hτP : P τ := (Finset.mem_filter.mp hτmem).2
  set c := τ.card with hc
  let e := τ.orderEmbOfFin rfl
  let y : Fin c → R := fun j => h (e j)
  have hyI : ∀ j, y j ∈ I := fun j => hhI _
  have hrange_y : Set.range y = h '' (τ : Set (Fin r)) := by
    rw [show y = h ∘ e from rfl, Set.range_comp, Finset.range_orderEmbOfFin]
  let x : Fin (c + d) → R := Fin.append y w
  have hx_left : ∀ i : Fin c, x (Fin.castAdd d i) = y i := fun i => Fin.append_left y w i
  have hx_right : ∀ j : Fin d, x (Fin.natAdd c j) = w j := fun j => Fin.append_right y w j
  have hrange_x : Set.range x = Set.range y ∪ Set.range w := by
    ext a
    constructor
    · rintro ⟨k, rfl⟩
      induction k using Fin.addCases with
      | left i => exact Or.inl ⟨i, (hx_left i).symm⟩
      | right j => exact Or.inr ⟨j, (hx_right j).symm⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨_, hx_left i⟩
      · exact ⟨_, hx_right j⟩
  have hspanx : Ideal.span (Set.range x) = maximalIdeal R := by
    rw [hrange_x, hrange_y]
    exact hτP

  have hle1 : n ≤ c + d := by
    have this : (Ideal.span (Set.range x)).spanFinrank ≤ (Set.range x).ncard :=
      Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range x)
    rw [hspanx] at this
    refine le_trans this ?_
    rw [← Set.image_univ]
    exact le_trans (Set.ncard_image_le Set.finite_univ) (by simp [Set.ncard_univ])
  have hle2 : c + d ≤ n := by
    obtain ⟨σ, hσc, hσ⟩ := exists_finset_card_le_spanFinrank_span_eq (maximalIdeal R) x hspanx
    let σy : Finset (Fin c) := Finset.univ.filter (fun i => Fin.castAdd d i ∈ σ)
    let σw : Finset (Fin d) := Finset.univ.filter (fun j => Fin.natAdd c j ∈ σ)
    have hcard : σy.card + σw.card ≤ σ.card := by
      have hdisj : Disjoint (σy.map (Fin.castAddEmb d)) (σw.map (Fin.natAddEmb c)) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hb
        have h1 : ((Fin.castAddEmb d i : Fin (c + d)) : ℕ) < c := by simp
        have h2 : c ≤ ((Fin.natAddEmb c j : Fin (c + d)) : ℕ) := by simp
        rw [hj] at h2
        omega
      have hsub : (σy.map (Fin.castAddEmb d)).disjUnion (σw.map (Fin.natAddEmb c)) hdisj ⊆ σ := by
        intro a ha
        rcases Finset.mem_disjUnion.mp ha with ha | ha
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
          exact (Finset.mem_filter.mp hi).2
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp ha
          exact (Finset.mem_filter.mp hj).2
      have := Finset.card_le_card hsub
      rwa [Finset.card_disjUnion, Finset.card_map, Finset.card_map] at this
    have hσw : d ≤ σw.card := by
      have hmap : (Ideal.span (x '' (σ : Set (Fin (c + d))))).map (Ideal.Quotient.mk I) =
          maximalIdeal (R ⧸ I) := by
        rw [hσ]
        exact IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
      rw [Ideal.map_span] at hmap
      have hwbm : ∀ j, wbar j ∈ maximalIdeal (R ⧸ I) := by
        intro j
        have hmem : wbar j ∈ Ideal.span (Set.range wbar) := Ideal.subset_span ⟨j, rfl⟩
        exact hwbar ▸ hmem
      have h1 : maximalIdeal (R ⧸ I) = Ideal.span (wbar '' (σw : Set (Fin d))) := by
        apply le_antisymm
        · refine le_trans (le_of_eq hmap.symm) ?_
          rw [Ideal.span_le]
          rintro _ ⟨a, ⟨k, hk, rfl⟩, rfl⟩
          induction k using Fin.addCases with
          | left i =>
            rw [hx_left, Ideal.Quotient.eq_zero_iff_mem.mpr (hyI i)]
            exact zero_mem _
          | right j =>
            rw [hx_right, hw]
            exact Ideal.subset_span ⟨j, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩), rfl⟩
        · rw [Ideal.span_le]
          rintro _ ⟨j, -, rfl⟩
          exact hwbm j
      have h2 : d ≤ (wbar '' (σw : Set (Fin d))).ncard := by
        have h3 : (Ideal.span (wbar '' (σw : Set (Fin d)))).spanFinrank ≤ (wbar '' (σw : Set (Fin d))).ncard :=
          Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)
        rw [← h1] at h3
        exact h3
      exact le_trans h2 (le_trans (Set.ncard_image_le (Set.toFinite _)) (by rw [Set.ncard_coe_finset]))
    have hσy : c ≤ σy.card := by
      let τ' : Finset (Fin r) := σy.map e.toEmbedding
      have hPτ' : P τ' := by
        apply le_antisymm
        · rw [Ideal.span_le]
          rintro _ (⟨k, -, rfl⟩ | ⟨j, rfl⟩)
          · exact hIm (hhI k)
          · exact hwm j
        · rw [← hσ, Ideal.span_le]
          rintro _ ⟨k, hk, rfl⟩
          induction k using Fin.addCases with
          | left i =>
            rw [hx_left]
            exact Ideal.subset_span (Or.inl ⟨e i, Finset.mem_coe.mpr (Finset.mem_map.mpr
              ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩), rfl⟩)
          | right j =>
            rw [hx_right]
            exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)
      have := hτmin τ' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPτ'⟩)
      rwa [Finset.card_map] at this
    omega
  have hcd : c + d = n := le_antisymm hle2 hle1
  have hrsop : IsRegularSystemOfParameters R (c + d) x := by
    refine ⟨hspanx, ?_⟩
    rw [hdimR, hcd]

  have hrange_left : Set.range (fun j : Fin c => x (Fin.castAdd d j)) = Set.range y := by
    congr 1
    funext j
    exact hx_left j
  have hJI : Ideal.span (Set.range y) ≤ I := Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hyI j)
  refine ⟨c, d, x, hrsop, ?_⟩
  rw [hrange_left]
  refine le_antisymm ?_ hJI
  by_contra hnot
  obtain ⟨a, haI, haJ⟩ := Set.not_subset.mp hnot
  let T : Finset (Fin (c + d)) := Finset.univ.map (Fin.castAddEmb d)
  have hJT : Ideal.span (x '' (T : Set (Fin (c + d)))) = Ideal.span (Set.range y) := by
    congr 1
    ext b
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hk)
      exact ⟨i, (hx_left i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.castAdd d i, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩), hx_left i⟩
  have hregJ := isRegularLocalRing_quotient hrsop T
  have : IsLocalRing (R ⧸ Ideal.span (x '' (T : Set (Fin (c + d))))) := hregJ.toIsLocalRing
  obtain ⟨hrsopJ, -⟩ := isRegularSystemOfParameters_quotient hrsop T
  have hTc : Tᶜ.card = d := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    omega
  have hdimJ : ringKrullDim (R ⧸ Ideal.span (x '' (T : Set (Fin (c + d))))) = d := by
    rw [← hrsopJ.2, hTc]
  have : IsDomain (R ⧸ Ideal.span (x '' (T : Set (Fin (c + d))))) := inferInstance
  have hJI' : Ideal.span (x '' (T : Set (Fin (c + d)))) ≤ I := by
    rw [hJT]
    exact hJI
  have haJ' : a ∉ Ideal.span (x '' (T : Set (Fin (c + d)))) := by
    rw [hJT]
    exact haJ
  have hne : Ideal.Quotient.mk (Ideal.span (x '' (T : Set (Fin (c + d))))) a ≠ 0 :=
    fun h0 => haJ' (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hne)
  let φ : (R ⧸ Ideal.span (x '' (T : Set (Fin (c + d))))) →+* R ⧸ I :=
    Ideal.Quotient.lift _ (Ideal.Quotient.mk I)
      (fun b hb => Ideal.Quotient.eq_zero_iff_mem.mpr (hJI' hb))
  let ψ : (R ⧸ Ideal.span (x '' (T : Set (Fin (c + d))))) ⧸
      Ideal.span {Ideal.Quotient.mk (Ideal.span (x '' (T : Set (Fin (c + d))))) a} →+* R ⧸ I :=
    Ideal.Quotient.lift _ φ (fun b hb => by
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hb
      rw [map_mul]
      simp [φ, Ideal.Quotient.eq_zero_iff_mem.mpr haI])
  have hψ : Function.Surjective ψ := by
    intro b
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨Ideal.Quotient.mk _ (Ideal.Quotient.mk _ b'), rfl⟩
  have h2 := ringKrullDim_le_of_surjective ψ hψ
  rw [hdimRI] at h2
  rw [hdimJ] at h1
  have h3 : ((d : ℕ) : WithBot ℕ∞) + 1 ≤ d := by
    exact le_trans (add_le_add_left h2 1) h1
  norm_cast at h3
  omega

end Together.Embedded.RegularQuotient
