import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FormalSmoothnessOfRegular

variable {P : Type*} [CommRing P] [IsLocalRing P]

lemma toCotangent_sum_mul {ι : Type*} [Fintype ι] (c : ι → P) (g : ι → maximalIdeal P)
    (h : (∑ i, c i * (g i : P)) ∈ maximalIdeal P) :
    (maximalIdeal P).toCotangent ⟨∑ i, c i * (g i : P), h⟩ =
      ∑ i, algebraMap P (ResidueField P) (c i) • (maximalIdeal P).toCotangent (g i) := by
  have e : (⟨∑ i, c i * (g i : P), h⟩ : maximalIdeal P) = ∑ i, c i • g i := by
    ext; simp [smul_eq_mul]
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, algebraMap_smul]

lemma ker_le_maximalIdeal {S : Type*} [CommRing S] [Nontrivial S] (ψ : P →+* S) :
    RingHom.ker ψ ≤ maximalIdeal P := by
  intro x hx
  by_contra h
  have hu : IsUnit x := IsLocalRing.notMem_maximalIdeal.mp h
  have := hu.map ψ
  rw [RingHom.mem_ker.mp hx] at this
  exact not_isUnit_zero this

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FormalSmoothnessOfRegular

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FormalSmoothnessOfRegular

open IsLocalRing

lemma finrank_cotangentSpace_le_card_add_card {P S : Type*} [CommRing P] [IsLocalRing P] [CommRing S] [IsLocalRing S]
    (ψ : P →+* S) (hψ : Function.Surjective ψ) (H : Finset S)
    (hH : Ideal.span (H : Set S) = maximalIdeal S) (b : Finset (CotangentSpace P))
    (hb : Submodule.span (ResidueField P) (b : Set (CotangentSpace P)) =
      Submodule.span (ResidueField P) {v | ∃ z : maximalIdeal P, (z : P) ∈ RingHom.ker ψ ∧
        (maximalIdeal P).toCotangent z = v}) :
    Module.finrank (ResidueField P) (CotangentSpace P) ≤ H.card + b.card := by
  classical
  have := IsLocalHom.of_surjective ψ hψ
  have hlift : ∀ t : H, ∃ p : maximalIdeal P, ψ p = t := by
    intro t
    obtain ⟨p, hp⟩ := hψ t
    have ht : (t : S) ∈ maximalIdeal S := hH ▸ Ideal.subset_span t.2
    refine ⟨⟨p, ?_⟩, hp⟩
    rw [← IsLocalRing.maximalIdeal_comap ψ, Ideal.mem_comap, hp]
    exact ht
  choose hl hhl using hlift
  let FV : Finset (CotangentSpace P) :=
    Finset.univ.image (fun t => (maximalIdeal P).toCotangent (hl t)) ∪ b
  have key : ∀ x : maximalIdeal P,
      (maximalIdeal P).toCotangent x ∈ Submodule.span (ResidueField P) (FV : Set _) := by
    intro x
    have hx : ψ x ∈ Ideal.map ψ (Ideal.span (Set.range fun t => (hl t : P))) := by
      rw [Ideal.map_span]
      have h1 : ψ x ∈ maximalIdeal S := (IsLocalRing.maximalIdeal_comap ψ).ge x.2
      rw [← hH] at h1
      refine (Ideal.span_mono ?_) h1
      intro t ht
      exact ⟨hl ⟨t, ht⟩, ⟨⟨t, ht⟩, rfl⟩, hhl _⟩
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective ψ hψ).mp hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun P).mp hy
    simp only [smul_eq_mul] at hc
    subst hc
    have hym : (∑ t, c t * (hl t : P)) ∈ maximalIdeal P :=
      Ideal.sum_mem _ fun t _ => Ideal.mul_mem_left _ _ (hl t).2
    have hxy : (x : P) - ∑ t, c t * (hl t : P) ∈ maximalIdeal P := sub_mem x.2 hym
    have hsplit : x = ⟨_, hym⟩ + ⟨_, hxy⟩ := by ext; simp
    rw [hsplit, map_add]
    refine add_mem ?_ ?_
    · rw [toCotangent_sum_mul]
      refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      simp only [FV, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ]
      exact Or.inl ⟨t, rfl⟩
    · have hs : (maximalIdeal P).toCotangent ⟨_, hxy⟩ ∈ Submodule.span (ResidueField P)
          {v | ∃ z : maximalIdeal P, (z : P) ∈ RingHom.ker ψ ∧ (maximalIdeal P).toCotangent z = v} :=
        Submodule.subset_span ⟨⟨_, hxy⟩, RingHom.mem_ker.mpr (by
          show ψ ((x : P) - _) = 0
          rw [map_sub, hyx, sub_self]), rfl⟩
      rw [← hb] at hs
      refine Submodule.span_mono ?_ hs
      simp only [FV, Finset.coe_union]
      exact Set.subset_union_right
  have htop : Submodule.span (ResidueField P) (FV : Set (CotangentSpace P)) = ⊤ := by
    refine eq_top_iff.mpr fun v _ => ?_
    obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ v
    exact key x
  calc Module.finrank (ResidueField P) (CotangentSpace P)
      = Module.finrank (ResidueField P) (⊤ : Submodule (ResidueField P) (CotangentSpace P)) := by
        rw [finrank_top]
    _ = (FV : Set (CotangentSpace P)).finrank (ResidueField P) := by rw [← htop]; rfl
    _ ≤ FV.card := finrank_span_finset_le_card FV
    _ ≤ (Finset.univ.image (fun t => (maximalIdeal P).toCotangent (hl t))).card + b.card :=
        Finset.card_union_le _ _
    _ ≤ H.card + b.card := by
        gcongr
        refine (Finset.card_image_le).trans ?_
        simp

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FormalSmoothnessOfRegular

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FormalSmoothnessOfRegular

open IsLocalRing

lemma exists_nat_eq_of_nonneg_of_le_natCast {x : WithBot ℕ∞} {k : ℕ} (h0 : 0 ≤ x) (h : x ≤ k) : ∃ n : ℕ, x = n := by
  induction x using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe y =>
    induction y using ENat.recTopCoe with
    | top =>
      exfalso
      have h' : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((k : ℕ∞) : WithBot ℕ∞) := h
      rw [WithBot.coe_le_coe] at h'
      exact (ENat.natCast_ne_top k) (top_le_iff.mp h')
    | coe n => exact ⟨n, rfl⟩

theorem ker_inf_maximalIdeal_sq_le_maximalIdeal_mul_ker {P S : Type*} [CommRing P] [CommRing S] [IsRegularLocalRing P] [IsRegularLocalRing S]
    (ψ : P →+* S) (hψ : Function.Surjective ψ) :
    RingHom.ker ψ ⊓ maximalIdeal P ^ 2 ≤ maximalIdeal P * RingHom.ker ψ := by
  classical
  let κ := ResidueField P
  let T := (maximalIdeal P).toCotangent
  let s : Set (CotangentSpace P) :=
    {v | ∃ z : maximalIdeal P, (z : P) ∈ RingHom.ker ψ ∧ T z = v}
  obtain ⟨b, hbs, hbspan, hbli⟩ := exists_linearIndependent κ s
  have hbfin : b.Finite := hbli.setFinite
  obtain ⟨B, -, hbB, hBspan, hBli⟩ :=
    exists_linearIndepOn_id_extension (K := κ) (s := b) (t := Set.univ) hbli (Set.subset_univ _)
  have hBfin : B.Finite := LinearIndependent.setFinite hBli
  have := hbfin.fintype
  have := hBfin.fintype
  have hfb : ∀ v : b, ∃ z : maximalIdeal P, (z : P) ∈ RingHom.ker ψ ∧ T z = v :=
    fun v => hbs v.2
  choose fb hfbJ hfbT using hfb
  have hgb : ∀ v : (B \ b : Set (CotangentSpace P)), ∃ z : maximalIdeal P, T z = v :=
    fun v => Ideal.toCotangent_surjective (maximalIdeal P) (v : CotangentSpace P)
  choose gb hgbT using hgb
  have hBtop : Submodule.span κ B = ⊤ := eq_top_iff.mpr fun v _ => hBspan (Set.mem_univ v)
  have hd : Module.finrank κ (CotangentSpace P) = B.ncard := by
    rw [← finrank_top, ← hBtop, finrank_span_set_eq_card hBli, Set.ncard_eq_toFinset_card']
  have hwd : b.ncard ≤ B.ncard := Set.ncard_le_ncard hbB hBfin
  obtain ⟨H, hHcard, hHspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (maximalIdeal S).fg_of_isNoetherianRing
  have hi := finrank_cotangentSpace_le_card_add_card ψ hψ H hHspan hbfin.toFinset (by rw [hbfin.coe_toFinset, hbspan])
  rw [hd, ← Set.ncard_eq_toFinset_card b hbfin, hHcard] at hi
  have hdimP : ((B.ncard : ℕ) : WithBot ℕ∞) = ringKrullDim P := by
    rw [← hd, ← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace P]
    exact IsRegularLocalRing.spanFinrank_maximalIdeal
  have hdimS : (((maximalIdeal S).spanFinrank : ℕ) : WithBot ℕ∞) = ringKrullDim S :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  let AF : Finset P := Finset.univ.image (fun v : b => (fb v : P))
  have hAFcard : AF.card ≤ b.ncard := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hJ'J : Ideal.span (AF : Set P) ≤ RingHom.ker ψ := by
    rw [Ideal.span_le]
    intro x hx
    simp only [AF, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
    obtain ⟨v, rfl⟩ := hx
    exact hfbJ v
  have hJJ' : RingHom.ker ψ ≤ Ideal.span (AF : Set P) := by
    by_contra hcon
    obtain ⟨r, hrJ, hrJ'⟩ := SetLike.not_le_iff_exists.mp hcon
    set J' := Ideal.span (AF : Set P) with hJ'def
    have hJ'm : J' ≤ maximalIdeal P := hJ'J.trans (ker_le_maximalIdeal ψ)
    have : Nontrivial (P ⧸ J') :=
      Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal P).ne_top hJ'm)
    have : IsLocalRing (P ⧸ J') :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk J') Ideal.Quotient.mk_surjective
    have hjac : (AF : Set P) ⊆ Ring.jacobson P := by
      rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
      exact Ideal.span_le.mp hJ'm
    have hK := ringKrullDim_le_ringKrullDim_quotient_add_card AF hjac
    let Ls : Set (maximalIdeal P) := Set.range fb ∪ Set.range gb
    have hLs : Submodule.span P Ls = ⊤ := by
      rw [← CotangentSpace.span_image_eq_top_iff]
      refine eq_top_iff.mpr (hBtop.symm.le.trans (Submodule.span_mono ?_))
      intro v hv
      by_cases hvb : v ∈ b
      · exact ⟨fb ⟨v, hvb⟩, Or.inl ⟨_, rfl⟩, hfbT _⟩
      · exact ⟨gb ⟨v, hv, hvb⟩, Or.inr ⟨_, rfl⟩, hgbT _⟩
    have hm : maximalIdeal P = Ideal.span (Subtype.val '' Ls) := by
      have := congrArg (Submodule.map (maximalIdeal P).subtype) hLs
      rw [Submodule.map_span, Submodule.map_subtype_top] at this
      exact this.symm
    let gens : Finset (P ⧸ J') := Finset.univ.image
      (fun v : (B \ b : Set (CotangentSpace P)) => Ideal.Quotient.mk J' (gb v : P))
    have hmQ : maximalIdeal (P ⧸ J') = Ideal.span (gens : Set (P ⧸ J')) := by
      rw [← IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk J')
        Ideal.Quotient.mk_surjective, hm, Ideal.map_span]
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        rcases hz with ⟨v, rfl⟩ | ⟨v, rfl⟩
        · have h0 : Ideal.Quotient.mk J' (fb v : P) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [AF]))
          rw [h0]
          exact zero_mem _
        · exact Ideal.subset_span (by simp [gens])
      · rw [Ideal.span_le]
        intro x hx
        simp only [gens, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
        obtain ⟨v, rfl⟩ := hx
        exact Ideal.subset_span ⟨(gb v : P), ⟨gb v, Or.inr ⟨v, rfl⟩, rfl⟩, rfl⟩
    have hsQ : (maximalIdeal (P ⧸ J')).spanFinrank ≤ B.ncard - b.ncard := by
      rw [hmQ]
      refine (Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet gens)).trans ?_
      rw [Set.ncard_coe_finset, ← Set.ncard_sdiff hbB hbfin]
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hQle := ringKrullDim_le_spanFinrank_maximalIdeal (P ⧸ J')
    obtain ⟨nQ, hnQ⟩ := exists_nat_eq_of_nonneg_of_le_natCast ringKrullDim_nonneg_of_nontrivial hQle
    rw [← hdimP, hnQ] at hK
    have hK' : B.ncard ≤ nQ + AF.card := by exact_mod_cast hK
    rw [hnQ] at hQle
    have hQle' : nQ ≤ (maximalIdeal (P ⧸ J')).spanFinrank := by exact_mod_cast hQle
    have hsn : (maximalIdeal (P ⧸ J')).spanFinrank ≤ nQ := by omega
    have : IsRegularLocalRing (P ⧸ J') :=
      IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (by rw [hnQ]; exact_mod_cast hsn)
    have : IsDomain (P ⧸ J') := IsRegularLocalRing.isDomain _
    have hr0 : Ideal.Quotient.mk J' r ≠ 0 := fun h => hrJ' (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hr0)
    let ψQ : P ⧸ J' →+* S := Ideal.Quotient.lift J' ψ (fun a ha => hJ'J ha)
    have hψQr : ψQ (Ideal.Quotient.mk J' r) = 0 := by
      simp only [ψQ]
      exact hrJ
    let ψQQ : (P ⧸ J') ⧸ Ideal.span {Ideal.Quotient.mk J' r} →+* S :=
      Ideal.Quotient.lift _ ψQ (by
        intro a ha
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
        rw [map_mul, hψQr, mul_zero])
    have hsurj : Function.Surjective ψQQ := by
      intro t
      obtain ⟨p, rfl⟩ := hψ t
      exact ⟨Ideal.Quotient.mk _ (Ideal.Quotient.mk J' p), rfl⟩
    have h2 := ringKrullDim_le_of_surjective ψQQ hsurj
    have h3 : (((maximalIdeal S).spanFinrank : ℕ) : WithBot ℕ∞) + 1 ≤ (nQ : WithBot ℕ∞) := by
      rw [hdimS, ← hnQ]
      exact le_trans (by gcongr) h1
    have h3' : (maximalIdeal S).spanFinrank + 1 ≤ nQ := by exact_mod_cast h3
    omega
  rintro j ⟨hjJ, hjm2⟩
  have hjJ' := hJJ' hjJ
  have hAF : (AF : Set P) = Set.range (fun v : b => (fb v : P)) := by
    simp [AF]
  rw [hAF] at hjJ'
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun P).mp hjJ'
  simp only [smul_eq_mul] at hc
  subst hc
  have hjm : (∑ v, c v * (fb v : P)) ∈ maximalIdeal P :=
    Ideal.sum_mem _ fun v _ => Ideal.mul_mem_left _ _ (fb v).2
  have h0 : T ⟨_, hjm⟩ = 0 := (Ideal.toCotangent_eq_zero _ _).mpr hjm2
  rw [show T ⟨_, hjm⟩ = _ from toCotangent_sum_mul c fb hjm] at h0
  have hfbT' : ∀ v, (maximalIdeal P).toCotangent (fb v) = (v : CotangentSpace P) := hfbT
  simp only [hfbT'] at h0
  have hc0 := (Fintype.linearIndependent_iff.mp hbli) (fun v => algebraMap P κ (c v)) h0
  refine Ideal.sum_mem _ fun v _ => Ideal.mul_mem_mul ?_ (hfbJ v)
  exact (residue_eq_zero_iff _).mp (hc0 v)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FormalSmoothnessOfRegular
