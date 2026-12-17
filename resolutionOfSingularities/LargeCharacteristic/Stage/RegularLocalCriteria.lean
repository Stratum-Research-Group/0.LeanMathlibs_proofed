import Desingularization.MathlibCompat.RingHom
import Mathlib

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

theorem regularLocalCriteria_of_span_eq {O : Type*} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] {e : ℕ} (z : Fin e → O) (hz : Ideal.span (Set.range z) = maximalIdeal O)
    (hdim : ((e : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim O) :
    IsRegularLocalRing O ∧
      ∀ a : Fin e → O, ∑ i, a i * z i ∈ maximalIdeal O ^ 2 → ∀ i, a i ∈ maximalIdeal O := by
  classical
  have hle : (maximalIdeal O).spanFinrank ≤ e := by
    rw [← hz]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range z)).trans ?_
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp)
  have hge := ringKrullDim_le_spanFinrank_maximalIdeal O
  have hle' : ((maximalIdeal O).spanFinrank : WithBot ℕ∞) ≤ ringKrullDim O :=
    le_trans (by exact_mod_cast hle) hdim
  have hreg : IsRegularLocalRing O := IsRegularLocalRing.of_spanFinrank_maximalIdeal_le O hle'
  refine ⟨hreg, fun a ha => ?_⟩
  have hzm : ∀ i, z i ∈ maximalIdeal O := fun i => hz ▸ Ideal.subset_span ⟨i, rfl⟩
  let zm : Fin e → maximalIdeal O := fun i => ⟨z i, hzm i⟩
  let zc : Fin e → CotangentSpace O := fun i => (maximalIdeal O).toCotangent (zm i)
  have hspan : Submodule.span (ResidueField O) (Set.range zc) = ⊤ := by
    have h := (CotangentSpace.span_image_eq_top_iff (R := O) (s := Set.range zm)).mpr (by
      apply Submodule.map_injective_of_injective (maximalIdeal O).injective_subtype
      rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
      exact hz)
    rwa [← Set.range_comp] at h
  have hfin : Module.finrank (ResidueField O) (CotangentSpace O) = e := by
    rw [← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
    have h2 : ((e : ℕ∞) : WithBot ℕ∞) ≤ ((maximalIdeal O).spanFinrank : WithBot ℕ∞) :=
      hdim.trans hge
    exact le_antisymm hle (by exact_mod_cast h2)
  have hli : LinearIndependent (ResidueField O) zc :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge (by rw [hfin, Fintype.card_fin])
  have hrel : ∑ i, residue O (a i) • zc i = 0 := by
    have h1 : ∀ i, residue O (a i) • zc i = (maximalIdeal O).toCotangent (a i • zm i) := by
      intro i
      rw [map_smul]
      exact IsScalarTower.algebraMap_smul (ResidueField O) (a i) (zc i)
    simp only [h1, ← map_sum]
    rw [Ideal.toCotangent_eq_zero]
    simpa [zm, Submodule.coe_sum, smul_eq_mul] using ha
  intro i
  have := Fintype.linearIndependent_iff.mp hli _ hrel i
  exact (residue_eq_zero_iff _).mp this

theorem regularLocalCriteria_of_quotient {O : Type*} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] (S : O) (hS : S ∈ maximalIdeal O) (hSnz : S ∈ nonZeroDivisors O)
    [IsRegularLocalRing (O ⧸ Ideal.span {S})] {s : ℕ} (z : Fin s → O)
    (hzm : ∀ i, z i ∈ maximalIdeal O)
    (hz : ∀ a : Fin s → O ⧸ Ideal.span {S},
      ∑ i, a i * Ideal.Quotient.mk (Ideal.span {S}) (z i) ∈ maximalIdeal (O ⧸ Ideal.span {S}) ^ 2 →
        ∀ i, a i ∈ maximalIdeal (O ⧸ Ideal.span {S})) :
    IsRegularLocalRing O ∧
      ∀ (a₀ : O) (a : Fin s → O), a₀ * S + ∑ i, a i * z i ∈ maximalIdeal O ^ 2 →
        a₀ ∈ maximalIdeal O ∧ ∀ i, a i ∈ maximalIdeal O := by
  classical
  set I : Ideal O := Ideal.span {S} with hIdef
  have hI : I ≤ maximalIdeal O := (Ideal.span_singleton_le_iff_mem _).mpr hS
  have hunit : ∀ x : O, IsUnit (Ideal.Quotient.mk I x) ↔ IsUnit x := by
    intro x
    refine ⟨fun h => ?_, fun h => h.map _⟩
    by_contra hx
    obtain ⟨u, hu⟩ := h
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : O ⧸ I)
    have h1 : Ideal.Quotient.mk I (x * y - 1) = 0 := by
      rw [map_sub, map_mul, hy, ← hu, Units.mul_inv, map_one, sub_self]
    rw [Ideal.Quotient.eq_zero_iff_mem] at h1
    have h2 : x * y ∈ maximalIdeal O := Ideal.mul_mem_right _ _ ((mem_maximalIdeal x).mpr hx)
    have h3 : (1 : O) ∈ maximalIdeal O := by
      have := sub_mem h2 (hI h1)
      simpa using this
    exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).mpr h3)
  have hcomap : ∀ x : O, Ideal.Quotient.mk I x ∈ maximalIdeal (O ⧸ I) ↔ x ∈ maximalIdeal O := by
    intro x
    rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, hunit]
  have hm2 : ∀ x ∈ maximalIdeal O ^ 2,
      Ideal.Quotient.mk I x ∈ maximalIdeal (O ⧸ I) ^ 2 := by
    intro x hx
    have h1 := Ideal.mem_map_of_mem (Ideal.Quotient.mk I) hx
    rw [Ideal.map_pow] at h1
    have hle : (maximalIdeal O).map (Ideal.Quotient.mk I) ≤ maximalIdeal (O ⧸ I) :=
      Ideal.map_le_iff_le_comap.mpr fun y hy => (hcomap y).mpr hy
    exact Ideal.pow_right_mono hle 2 h1

  obtain ⟨T, hTcard, hTspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (IsNoetherian.noetherian (maximalIdeal (O ⧸ I)))
  set d := (maximalIdeal (O ⧸ I)).spanFinrank with hd
  let t : Fin d → O ⧸ I := fun j => (T.equivFin.symm (Fin.cast hTcard.symm j) : O ⧸ I)
  have hrange : Set.range t = (T : Set (O ⧸ I)) := by
    ext y
    constructor
    · rintro ⟨j, rfl⟩
      exact (T.equivFin.symm _).2
    · intro hy
      refine ⟨Fin.cast hTcard (T.equivFin ⟨y, hy⟩), ?_⟩
      simp [t]
  have htspan : Ideal.span (Set.range t) = maximalIdeal (O ⧸ I) := by
    rw [hrange]
    exact hTspan
  let l : O ⧸ I → O := Function.surjInv Ideal.Quotient.mk_surjective
  have hl : ∀ y, Ideal.Quotient.mk I (l y) = y := Function.surjInv_eq Ideal.Quotient.mk_surjective
  let g : Fin d → O := fun j => l (t j)
  have hgm : ∀ j, g j ∈ maximalIdeal O := fun j => (hcomap _).mp (by
    rw [hl]
    exact htspan ▸ Ideal.subset_span ⟨j, rfl⟩)
  let z' : Fin (d + 1) → O := Fin.cons S g
  have hz'span : Ideal.span (Set.range z') = maximalIdeal O := by
    refine le_antisymm (Ideal.span_le.mpr ?_) fun x hx => ?_
    · rintro _ ⟨j, rfl⟩
      refine Fin.cases ?_ (fun j => ?_) j
      · exact hS
      · exact hgm j
    · have hx' : Ideal.Quotient.mk I x ∈ Ideal.span (Set.range t) := htspan ▸ (hcomap x).mpr hx
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hx'
      have hdiff : x - ∑ j, l (c j) * g j ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, ← hc]
        simp only [map_mul, hl, smul_eq_mul, g, sub_self]
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hdiff
      have hxe : x = r * S + ∑ j, l (c j) * g j := by rw [hr]; ring
      rw [hxe]
      refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
        (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j.succ, ?_⟩))
      simp [z']

  have hdimq : ringKrullDim (O ⧸ I) = ((d : ℕ∞) : WithBot ℕ∞) := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := O ⧸ I)]
    rfl
  have hdimO : ringKrullDim (O ⧸ I) + 1 = ringKrullDim O :=
    ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hSnz hS
  have hdim : (((d + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim O := by
    rw [← hdimO, hdimq]
    exact le_of_eq (by push_cast; rfl)
  obtain ⟨hreg, hind⟩ := regularLocalCriteria_of_span_eq z' hz'span hdim
  refine ⟨hreg, fun a₀ a ha => ?_⟩
  have hai : ∀ i, a i ∈ maximalIdeal O := by
    have h1 := hm2 _ ha
    rw [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self S), mul_zero,
      zero_add, map_sum] at h1
    simp only [map_mul] at h1
    intro i
    exact (hcomap _).mp (hz (fun i => Ideal.Quotient.mk I (a i)) h1 i)
  refine ⟨?_, hai⟩
  have hsum : ∑ i, a i * z i ∈ maximalIdeal O ^ 2 :=
    Ideal.sum_mem _ fun i _ => by
      rw [pow_two]
      exact Ideal.mul_mem_mul (hai i) (hzm i)
  have ha₀ : a₀ * S ∈ maximalIdeal O ^ 2 := by
    have := sub_mem ha hsum
    simpa using this
  by_contra hna
  have hu : IsUnit a₀ := by
    by_contra h
    exact hna ((mem_maximalIdeal a₀).mpr h)
  have hSm2 : S ∈ maximalIdeal O ^ 2 := by
    obtain ⟨u, rfl⟩ := hu
    have := Ideal.mul_mem_left (maximalIdeal O ^ 2) (↑u⁻¹ : O) ha₀
    rwa [← mul_assoc, Units.inv_mul, one_mul] at this
  have h0 := hind (Fin.cons 1 0) (by
    rw [Fin.sum_univ_succ]
    simpa [z'] using hSm2) 0
  exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using h0))

open Classical in

theorem regularLocalCriteria_localization_mvPolynomial {A : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] {a : ℕ} (t : Fin a → A) (ht : Ideal.span (Set.range t) = maximalIdeal A)
    (hdim : ((a : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim A) {s : ℕ}
    (Q : Ideal (MvPolynomial (Fin s) A)) [Q.IsPrime]
    (hQ : Q.comap MvPolynomial.C = maximalIdeal A) :
    IsRegularLocalRing (Localization.AtPrime Q) ∧
      ∀ (α : Fin a → Localization.AtPrime Q) (β : Fin s → Localization.AtPrime Q),
        ∑ i, α i * algebraMap (MvPolynomial (Fin s) A) (Localization.AtPrime Q) (MvPolynomial.C (t i)) +
            ∑ k ∈ Finset.univ.filter (fun k => MvPolynomial.X k ∈ Q),
              β k * algebraMap (MvPolynomial (Fin s) A) (Localization.AtPrime Q) (MvPolynomial.X k) ∈
          maximalIdeal (Localization.AtPrime Q) ^ 2 →
        (∀ i, α i ∈ maximalIdeal (Localization.AtPrime Q)) ∧
          ∀ k, MvPolynomial.X k ∈ Q → β k ∈ maximalIdeal (Localization.AtPrime Q) := by
  classical
  set R := MvPolynomial (Fin s) A
  set L := Localization.AtPrime Q
  set m := maximalIdeal A
  set I₀ : Ideal R := m.map (algebraMap A R) with hI₀
  have hCeq : (algebraMap A R) = MvPolynomial.C := rfl
  have hI₀Q : I₀ ≤ Q := by
    rw [hI₀, Ideal.map_le_iff_le_comap, hCeq, hQ]
  set Qb : Ideal (R ⧸ I₀) := Q.map (Ideal.Quotient.mk I₀) with hQb
  have hker : RingHom.ker (Ideal.Quotient.mk I₀) ≤ Q := by rw [Ideal.mk_ker]; exact hI₀Q
  have _ : Qb.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hmemQb : ∀ x : R, Ideal.Quotient.mk I₀ x ∈ Qb ↔ x ∈ Q := by
    intro x
    rw [hQb, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have : y - x ∈ I₀ := Ideal.Quotient.eq.mp hyx
      have := sub_mem hy (hI₀Q this)
      simpa using this
    · exact fun hx => ⟨x, hx, rfl⟩

  have _ : Q.LiesOver m := ⟨by rw [Ideal.under_def, ← hCeq] at *; exact hQ.symm⟩
  have hht : Q.height = m.height + Qb.height :=
    Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown m Q
  have hdimL : ringKrullDim L = (Q.height : WithBot ℕ∞) :=
    IsLocalization.AtPrime.ringKrullDim_eq_height Q L
  have hmA : (m.height : WithBot ℕ∞) = ringKrullDim A := maximalIdeal_height_eq_ringKrullDim

  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  have _ : IsRegularRing (R ⧸ I₀) :=
    IsRegularRing.of_ringEquiv (MvPolynomial.quotientEquivQuotientMvPolynomial m).toRingEquiv
  set Lb := Localization.AtPrime Qb
  have hdimLb : ringKrullDim Lb = (Qb.height : WithBot ℕ∞) :=
    IsLocalization.AtPrime.ringKrullDim_eq_height Qb Lb
  have hregLb : IsRegularLocalRing Lb := inferInstance

  obtain ⟨Y, hYcard, hYspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (IsNoetherian.noetherian (maximalIdeal Lb))
  set h' := Y.card with hh'
  let yv : Fin h' → Lb := fun j => (Y.equivFin.symm j : Lb)
  have hyvY : Set.range yv = (Y : Set Lb) := by
    ext y
    constructor
    · rintro ⟨j, rfl⟩
      exact (Y.equivFin.symm j).2
    · intro hy
      exact ⟨Y.equivFin ⟨y, hy⟩, by simp [yv]⟩
  have hyvm : ∀ j, yv j ∈ maximalIdeal Lb := fun j =>
    hYspan ▸ Submodule.subset_span (hyvY ▸ Set.mem_range_self j)
  have hrep : ∀ j, ∃ g : R, g ∈ Q ∧ ∃ u : Qb.primeCompl,
      algebraMap (R ⧸ I₀) Lb (Ideal.Quotient.mk I₀ g) = yv j * algebraMap (R ⧸ I₀) Lb u := by
    intro j
    obtain ⟨⟨x, u⟩, hxu⟩ := IsLocalization.mk'_surjective Qb.primeCompl (yv j)
    have hx : algebraMap (R ⧸ I₀) Lb x = yv j * algebraMap (R ⧸ I₀) Lb u := by
      rw [← hxu, IsLocalization.mk'_spec]
    have hxQ : x ∈ Qb := by
      rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff Lb Qb, hx]
      exact Ideal.mul_mem_right _ _ (hyvm j)
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨g, (hmemQb g).mp hxQ, u, hx⟩
  choose g hgQ u hgu using hrep
  let gb : Fin h' → Lb := fun j => algebraMap (R ⧸ I₀) Lb (Ideal.Quotient.mk I₀ (g j))
  have hgbspan : Ideal.span (Set.range gb) = maximalIdeal Lb := by
    refine le_antisymm (Ideal.span_le.mpr ?_) ?_
    · rintro _ ⟨j, rfl⟩
      simp only [gb, hgu]
      exact Ideal.mul_mem_right _ _ (hyvm j)
    · rw [← hYspan, ← hyvY]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      have hunit : IsUnit (algebraMap (R ⧸ I₀) Lb (u j)) :=
        IsLocalization.map_units Lb (u j)
      obtain ⟨v, hv⟩ := hunit
      have : yv j = gb j * ↑v⁻¹ := by
        simp only [gb, hgu, ← hv, mul_assoc, Units.mul_inv, mul_one]
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)

  let T : Fin a → L := fun i => algebraMap R L (MvPolynomial.C (t i))
  let Gg : Fin h' → L := fun j => algebraMap R L (g j)
  let gens : Fin (a + h') → L := Fin.append T Gg
  set J := Ideal.span (Set.range gens) with hJ
  have hTJ : ∀ i, T i ∈ J := fun i =>
    Ideal.subset_span ⟨Fin.castAdd h' i, Fin.append_left T Gg i⟩
  have hGJ : ∀ j, Gg j ∈ J := fun j =>
    Ideal.subset_span ⟨Fin.natAdd a j, Fin.append_right T Gg j⟩
  have hmax : ∀ x : R, algebraMap R L x ∈ maximalIdeal L ↔ x ∈ Q := fun x =>
    IsLocalization.AtPrime.to_map_mem_maximal_iff L Q x
  have hI₀J : I₀.map (algebraMap R L) ≤ J := by
    rw [hI₀, ← ht, Ideal.map_span, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
    exact hTJ i
  have hspan : J = maximalIdeal L := by
    refine le_antisymm (Ideal.span_le.mpr ?_) ?_
    · rintro _ ⟨j, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · show Fin.append T Gg (Fin.castAdd h' i) ∈ _
        rw [Fin.append_left]
        exact (hmax _).mpr (hI₀Q (Ideal.mem_map_of_mem _ ((ht ▸ Ideal.subset_span ⟨i, rfl⟩ :
          t i ∈ m))))
      · show Fin.append T Gg (Fin.natAdd a i) ∈ _
        rw [Fin.append_right]
        exact (hmax _).mpr (hgQ i)
    · rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap]
      have hxb : algebraMap (R ⧸ I₀) Lb (Ideal.Quotient.mk I₀ x) ∈ Ideal.span (Set.range gb) := by
        rw [hgbspan, IsLocalization.AtPrime.to_map_mem_maximal_iff Lb Qb, hmemQb]
        exact hx
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hxb
      obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples Qb.primeCompl Finset.univ c
      choose c' hc' using fun j => hb j (Finset.mem_univ j)
      have heq : algebraMap (R ⧸ I₀) Lb (↑b * Ideal.Quotient.mk I₀ x) =
          algebraMap (R ⧸ I₀) Lb (∑ j, c' j * Ideal.Quotient.mk I₀ (g j)) := by
        rw [map_mul, ← hc, Finset.mul_sum, RingHom.map_finsetSum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, hc']
        simp only [smul_eq_mul, Algebra.smul_def, gb]
        ring
      obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists Qb.primeCompl Lb).mp heq
      obtain ⟨w0, hw0⟩ := Ideal.Quotient.mk_surjective (w : R ⧸ I₀)
      obtain ⟨b0, hb0⟩ := Ideal.Quotient.mk_surjective (b : R ⧸ I₀)
      choose c0 hc0 using fun j => Ideal.Quotient.mk_surjective (c' j)
      have hw0Q : w0 ∉ Q := fun h => w.2 (by rw [← hw0]; exact (hmemQb w0).mpr h)
      have hb0Q : b0 ∉ Q := fun h => b.2 (by rw [← hb0]; exact (hmemQb b0).mpr h)
      have hdiff : w0 * b0 * x - w0 * ∑ j, c0 j * g j ∈ I₀ := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, map_mul, map_sum, hw0, hb0,
          mul_assoc, hw]
        simp only [map_mul, hc0, sub_self]
      have hmemJ : algebraMap R L (w0 * b0) * algebraMap R L x ∈ J := by
        rw [← map_mul]
        have e : w0 * b0 * x = (w0 * b0 * x - w0 * ∑ j, c0 j * g j) + w0 * ∑ j, c0 j * g j := by
          ring
        rw [e, map_add]
        refine J.add_mem (hI₀J (Ideal.mem_map_of_mem _ hdiff)) ?_
        rw [map_mul, map_sum]
        exact J.mul_mem_left _ (J.sum_mem fun j _ => by rw [map_mul]; exact J.mul_mem_left _ (hGJ j))
      have hunit : IsUnit (algebraMap R L (w0 * b0)) :=
        IsLocalization.map_units L (⟨w0 * b0, fun h =>
          (‹Q.IsPrime›.mem_or_mem h).elim hw0Q hb0Q⟩ : Q.primeCompl)
      obtain ⟨v, hv⟩ := hunit
      have := J.mul_mem_left (↑v⁻¹ : L) hmemJ
      rwa [← hv, ← mul_assoc, Units.inv_mul, one_mul] at this

  have hh'ht : ((h' : ℕ) : ℕ∞) = Qb.height := by
    have h1 := IsRegularLocalRing.spanFinrank_maximalIdeal (R := Lb)
    rw [hdimLb, ← hYcard] at h1
    exact_mod_cast h1
  have ha' : (a : ℕ∞) ≤ m.height := by
    rw [← hmA] at hdim
    exact_mod_cast hdim
  have hcount : (((a + h' : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim L := by
    rw [hdimL, hht, Nat.cast_add, hh'ht]
    exact WithBot.coe_le_coe.mpr (add_le_add ha' le_rfl)
  obtain ⟨hreg, hind⟩ := regularLocalCriteria_of_span_eq gens hspan hcount
  refine ⟨hreg, fun α β hαβ => ?_⟩
  set K := Finset.univ.filter (fun k => MvPolynomial.X k ∈ Q) with hK
  have hXm : ∀ k ∈ K, algebraMap R L (MvPolynomial.X k) ∈ maximalIdeal L := fun k hk =>
    (hmax _).mpr (Finset.mem_filter.mp hk).2
  have hTm : ∀ i, T i ∈ maximalIdeal L := fun i => hspan ▸ hTJ i

  have hβ : ∀ k, MvPolynomial.X k ∈ Q → β k ∈ maximalIdeal L := by
    intro k0 hk0
    have hk0K : k0 ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk0⟩
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples Q.primeCompl Finset.univ
      (Sum.elim α β)
    choose f hf using fun i => hb i (Finset.mem_univ i)
    set F : R := ∑ i, f (Sum.inl i) * MvPolynomial.C (t i) +
      ∑ k ∈ K, f (Sum.inr k) * MvPolynomial.X k with hFdef
    have hFL : algebraMap R L F = algebraMap R L b *
        (∑ i, α i * algebraMap R L (MvPolynomial.C (t i)) +
          ∑ k ∈ K, β k * algebraMap R L (MvPolynomial.X k)) := by
      rw [hFdef, map_add, map_sum, map_sum, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, hf, Algebra.smul_def]
        simp only [Sum.elim_inl]
        ring
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, hf, Algebra.smul_def]
        simp only [Sum.elim_inr]
        ring
    have hFm2 : algebraMap R L F ∈ (Q ^ 2).map (algebraMap R L) := by
      rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal, hFL]
      exact Ideal.mul_mem_left _ _ hαβ
    obtain ⟨⟨x, c⟩, hxc⟩ := (IsLocalization.mem_map_algebraMap_iff Q.primeCompl L).mp hFm2
    rw [← map_mul] at hxc
    obtain ⟨e, he⟩ := (IsLocalization.eq_iff_exists Q.primeCompl L).mp hxc
    set w : R := ↑e * ↑c with hw
    have hwQ : w ∉ Q := fun h => (‹Q.IsPrime›.mem_or_mem h).elim e.2 c.2
    have hwF : w * F ∈ Q ^ 2 := by
      have : ↑e * (F * ↑c) = w * F := by rw [hw]; ring
      rw [← this, he]
      exact Ideal.mul_mem_left _ _ x.2
    let D := MvPolynomial.pderiv (R := A) k0
    have hD2 : ∀ y ∈ Q ^ 2, D y ∈ Q := by
      intro y hy
      rw [pow_two] at hy
      refine Submodule.mul_induction_on hy (fun q1 hq1 q2 hq2 => ?_) (fun y1 y2 h1 h2 => ?_)
      · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact Q.add_mem (Q.mul_mem_right _ hq1) (Q.mul_mem_right _ hq2)
      · rw [map_add]
        exact Q.add_mem h1 h2
    have hFQ : F ∈ Q := by
      rw [hFdef]
      refine Q.add_mem (Q.sum_mem fun i _ => Q.mul_mem_left _ (hI₀Q ?_))
        (Q.sum_mem fun k hk => Q.mul_mem_left _ (Finset.mem_filter.mp hk).2)
      exact Ideal.mem_map_of_mem _ ((ht ▸ Ideal.subset_span ⟨i, rfl⟩ : t i ∈ m))
    have hDF : D F ∈ Q := by
      have h1 := hD2 _ hwF
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
      have h2 : F * D w ∈ Q := Q.mul_mem_right _ hFQ
      have h3 : w * D F ∈ Q := by
        have := Q.sub_mem h1 h2
        simpa using this
      exact (‹Q.IsPrime›.mem_or_mem h3).resolve_left hwQ
    have hDFe : D F = (∑ i, MvPolynomial.C (t i) * D (f (Sum.inl i))) +
        (∑ k ∈ K, MvPolynomial.X k * D (f (Sum.inr k))) + f (Sum.inr k0) := by
      rw [hFdef, map_add, map_sum, map_sum]
      simp only [Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_C, mul_zero, zero_add,
        MvPolynomial.pderiv_X, D]
      rw [Finset.sum_add_distrib, Finset.sum_eq_single k0]
      · simp
        ring
      · intro k _ hk
        simp [hk]
      · intro h
        exact absurd hk0K h
    have hβ0 : f (Sum.inr k0) ∈ Q := by
      have h4 : (∑ i, MvPolynomial.C (t i) * D (f (Sum.inl i))) +
          (∑ k ∈ K, MvPolynomial.X k * D (f (Sum.inr k))) ∈ Q := by
        refine Q.add_mem (Q.sum_mem fun i _ => Q.mul_mem_right _ (hI₀Q ?_))
          (Q.sum_mem fun k hk => Q.mul_mem_right _ (Finset.mem_filter.mp hk).2)
        exact Ideal.mem_map_of_mem _ ((ht ▸ Ideal.subset_span ⟨i, rfl⟩ : t i ∈ m))
      have := Q.sub_mem hDF h4
      rw [hDFe] at this
      simpa using this
    have h5 : algebraMap R L b * β k0 ∈ maximalIdeal L := by
      have := (hmax _).mpr hβ0
      rwa [hf, Algebra.smul_def] at this
    obtain ⟨v, hv⟩ := IsLocalization.map_units L b
    have := Ideal.mul_mem_left (maximalIdeal L) (↑v⁻¹ : L) h5
    rwa [← hv, ← mul_assoc, Units.inv_mul, one_mul] at this
  refine ⟨fun i => ?_, hβ⟩

  have hXsum : ∑ k ∈ K, β k * algebraMap R L (MvPolynomial.X k) ∈ maximalIdeal L ^ 2 :=
    Ideal.sum_mem _ fun k hk => by
      rw [pow_two]
      exact Ideal.mul_mem_mul (hβ k (Finset.mem_filter.mp hk).2) (hXm k hk)
  have hTsum : ∑ i, α i * T i ∈ maximalIdeal L ^ 2 := by
    have := Ideal.sub_mem _ hαβ hXsum
    rwa [add_sub_cancel_right] at this
  have hrel := hind (Fin.append α 0) (by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero]
    have e : ∀ i, gens (Fin.castAdd h' i) = T i := fun i => Fin.append_left T Gg i
    simp only [e]
    exact hTsum) (Fin.castAdd h' i)
  rwa [Fin.append_left] at hrel

end LargeCharacteristic

end
