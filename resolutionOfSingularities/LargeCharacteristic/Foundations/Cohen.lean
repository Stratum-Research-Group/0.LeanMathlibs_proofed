import LargeCharacteristic.ClassDD
import LargeCharacteristic.Foundations.Dimension
import LargeCharacteristic.Foundations.CompleteLocal

noncomputable section

namespace LargeCharacteristic

open IsLocalRing MvPowerSeries
open scoped Pointwise

universe u

private theorem cohen_ringKrullDim_eq_of_finite {A E : Type*} [CommRing A] [CommRing E]
    (f : A →+* E) (hf : f.Finite) (hinj : Function.Injective f) :
    ringKrullDim A = ringKrullDim E := by
  letI := f.toAlgebra
  have : Module.Finite A E := hf
  have : Algebra.IsIntegral A E := Algebra.IsIntegral.of_finite A E
  exact ringKrullDim_eq_of_isIntegral hinj

private theorem cohen_ringKrullDim_mvPowerSeries_fin (n : ℕ) (k : Type*) [Field k] :
    ringKrullDim (MvPowerSeries (Fin n) k) = n := by
  rw [ringKrullDim_mvPowerSeries, Fintype.card_fin]

private theorem cohen_ringKrullDim_lt_of_finite {n : ℕ} {k E : Type*} [Field k] [CommRing E]
    (f : MvPowerSeries (Fin n) k →+* E) (hf : f.Finite) (hker : RingHom.ker f ≠ ⊥) :
    ringKrullDim E < n := by
  have : IsDomain (MvPowerSeries (Fin n) k) := NoZeroDivisors.to_isDomain _
  have hfk : (RingHom.kerLift f).Finite := by
    apply RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk (RingHom.ker f))
    have hc : (RingHom.kerLift f).comp (Ideal.Quotient.mk (RingHom.ker f)) = f :=
      RingHom.ext fun x => RingHom.kerLift_mk f x
    rw [hc]
    exact hf
  have h1 := cohen_ringKrullDim_eq_of_finite _ hfk (RingHom.kerLift_injective f)
  have h2 := ringKrullDim_quotient_lt (RingHom.ker f) hker
    (by rw [cohen_ringKrullDim_mvPowerSeries_fin]; exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top n))
  rw [← h1, ← cohen_ringKrullDim_mvPowerSeries_fin n k]
  exact h2

section Cohen

variable {D : Type*} [CommRing D] [IsNoetherianRing D] [IsLocalRing D]
  [IsAdicComplete (maximalIdeal D) D]

theorem cohen_finite_injective (ι : ResidueField D →+* D) (hι : ∀ c, residue D (ι c) = c)
    {n : ℕ} (hn : ringKrullDim D = n) (t : Fin n → D) (ht : ∀ i, t i ∈ maximalIdeal D)
    (hprim : (Ideal.span (Set.range t)).radical = maximalIdeal D)
    (Φ : MvPowerSeries (Fin n) (ResidueField D) →+* D) (hΦ : Φ.comp C = ι)
    (hΦX : ∀ i, Φ (X i) = t i) : Φ.Finite ∧ Function.Injective Φ := by
  have hfin : IsArtinianRing (D ⧸ Ideal.span (Set.range t)) := by
    set J := Ideal.span (Set.range t) with hJ
    have hJm : J ≤ maximalIdeal D := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact ht i)
    have : Nontrivial (D ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (maximalIdeal.isMaximal D).ne_top hJm)
    have : IsLocalRing (D ⧸ J) :=
      .of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    rw [isArtinianRing_iff_krullDimLE_zero]
    refine Ring.KrullDimLE.mk₀ fun Q hQ => ?_
    have hc : (Q.comap (Ideal.Quotient.mk J)).IsPrime := Ideal.IsPrime.comap _ (hK := hQ)
    have hQm : maximalIdeal (D ⧸ J) ≤ Q := by
      rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective,
        Ideal.map_le_iff_le_comap, ← hprim]
      exact hc.radical_le_iff.mpr fun x hx => by
        rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact Q.zero_mem
    rw [le_antisymm (IsLocalRing.le_maximalIdeal hQ.ne_top) hQm]
    exact maximalIdeal.isMaximal _
  have hΦfin : Φ.Finite := finite_of_coefficientField ι hι t ht hfin Φ hΦ hΦX
  refine ⟨hΦfin, ?_⟩
  by_contra hni
  have hker : RingHom.ker Φ ≠ ⊥ := fun h => hni ((RingHom.injective_iff_ker_eq_bot Φ).mpr h)
  have := cohen_ringKrullDim_lt_of_finite Φ hΦfin hker
  rw [hn] at this
  exact lt_irrefl _ this

theorem cohen_bijective (ι : ResidueField D →+* D) (hι : ∀ c, residue D (ι c) = c)
    {n : ℕ} (hn : ringKrullDim D = n) (t : Fin n → D)
    (hm : Ideal.span (Set.range t) = maximalIdeal D)
    (Φ : MvPowerSeries (Fin n) (ResidueField D) →+* D) (hΦ : Φ.comp C = ι)
    (hΦX : ∀ i, Φ (X i) = t i) : Function.Bijective Φ := by
  have ht : ∀ i, t i ∈ maximalIdeal D := fun i => hm ▸ Ideal.subset_span ⟨i, rfl⟩
  have hprim : (Ideal.span (Set.range t)).radical = maximalIdeal D := by
    rw [hm]
    exact (maximalIdeal.isMaximal D).isPrime.radical
  obtain ⟨hfin, hinj⟩ := cohen_finite_injective ι hι hn t ht hprim Φ hΦ hΦX
  refine ⟨hinj, ?_⟩
  letI := Φ.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin n) (ResidueField D)) D := hfin
  have hXm : ∀ i, (X i : MvPowerSeries (Fin n) (ResidueField D)) ∈
      maximalIdeal (MvPowerSeries (Fin n) (ResidueField D)) := fun i =>
    (mem_maximalIdeal _).mpr fun hu => by
      simpa using hu.map (MvPowerSeries.constantCoeff (R := ResidueField D) (σ := Fin n))
  have hmD : maximalIdeal D ≤
      (maximalIdeal (MvPowerSeries (Fin n) (ResidueField D))).map Φ := by
    rw [← hm, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [← hΦX i]
    exact Ideal.mem_map_of_mem Φ (hXm i)
  have hN : (⊤ : Submodule (MvPowerSeries (Fin n) (ResidueField D)) D) ≤
      Submodule.span (MvPowerSeries (Fin n) (ResidueField D)) {1} ⊔
        maximalIdeal (MvPowerSeries (Fin n) (ResidueField D)) • ⊤ := by
    intro d _
    have hsplit : d = ι (residue D d) + (d - ι (residue D d)) := by ring
    rw [hsplit]
    refine Submodule.add_mem_sup ?_ ?_
    · refine Submodule.mem_span_singleton.mpr ⟨C (residue D d), ?_⟩
      rw [Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra, ← hΦ, RingHom.comp_apply]
    · rw [Ideal.smul_top_eq_map, RingHom.algebraMap_toAlgebra, Submodule.restrictScalars_mem]
      apply hmD
      rw [← residue_eq_zero_iff, map_sub, hι, sub_self]
  have htop := Submodule.le_of_le_smul_of_le_jacobson_bot (Module.Finite.fg_top)
    (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge hN
  intro d
  obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.mp (htop (Submodule.mem_top : d ∈ ⊤))
  refine ⟨v, ?_⟩
  rw [← hv, Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra]

end Cohen

theorem IsRegularLocalRing.exists_span_eq_maximalIdeal (R : Type*) [CommRing R]
    [IsRegularLocalRing R] :
    ∃ (n : ℕ) (t : Fin n → R), ringKrullDim R = n ∧ Ideal.span (Set.range t) = maximalIdeal R := by
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (maximalIdeal R).fg_of_isNoetherianRing
  refine ⟨s.card, fun i => (s.equivFin.symm i : R), ?_, ?_⟩
  · rw [hs]
    exact (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
  · have hr : Set.range (fun i => (s.equivFin.symm i : R)) = (s : Set R) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact (s.equivFin.symm i).2
      · intro hx
        exact ⟨s.equivFin ⟨x, hx⟩, by simp⟩
    rw [hr]
    exact hspan

private theorem regularDomain_exists_avoid (R : Type u) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (hd : ringKrullDim R ≠ 0) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ ∀ P ∈ minimalPrimes R, x ∉ P := by
  classical
  have hm2 : ¬ maximalIdeal R ≤ maximalIdeal R ^ 2 := by
    intro h
    have hbot : maximalIdeal R = ⊥ := by
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) (maximalIdeal R)
        (maximalIdeal R).fg_of_isNoetherianRing
      · rwa [smul_eq_mul, ← pow_two]
      · exact (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    exact hd (ringKrullDim_eq_zero_of_isField (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hbot))
  have hmin : ∀ P ∈ minimalPrimes R, ¬ maximalIdeal R ≤ P := by
    intro P hP h
    have hPp : P.IsPrime := hP.1.1
    have hPm : P = maximalIdeal R := le_antisymm (IsLocalRing.le_maximalIdeal hPp.ne_top) h
    apply hd
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hPm, Ideal.height_eq_zero_iff.mpr hP]
    rfl
  have hfin := minimalPrimes.finite_of_isNoetherianRing (R := R)
  let s : Finset (Ideal R) := insert (maximalIdeal R ^ 2) hfin.toFinset
  have hp : ∀ i ∈ s, i ≠ maximalIdeal R ^ 2 → i ≠ maximalIdeal R ^ 2 → i.IsPrime := by
    intro i hi h1 _
    rcases Finset.mem_insert.mp hi with h | h
    · exact absurd h h1
    · exact (hfin.mem_toFinset.mp h).1.1
  have hnot : ¬ ((maximalIdeal R : Set R) ⊆ ⋃ i ∈ (↑s : Set (Ideal R)), (i : Set R)) := by
    rw [Ideal.subset_union_prime (f := fun i => i) (maximalIdeal R ^ 2) (maximalIdeal R ^ 2) hp]
    rintro ⟨i, hi, hle⟩
    rcases Finset.mem_insert.mp hi with h | h
    · subst h
      exact hm2 hle
    · exact hmin i (hfin.mem_toFinset.mp h) hle
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hnot
  refine ⟨x, hx, fun h => hx' ?_, fun P hP h => hx' ?_⟩
  · exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)) h
  · exact Set.mem_biUnion
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hP))) h

private theorem regularDomain_exists_gens (R : Type u) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] {d : ℕ} (hd : (maximalIdeal R).spanFinrank = d + 1) {x : R}
    (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    ∃ y : Fin d → R, Ideal.span (insert x (Set.range y)) = maximalIdeal R := by
  have hV : Module.finrank (ResidueField R) (CotangentSpace R) = d + 1 := by
    rw [← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, hd]
  let xm : maximalIdeal R := ⟨x, hx⟩
  let v : CotangentSpace R := (maximalIdeal R).toCotangent xm
  have hv : v ≠ 0 := fun h => hx2 ((Ideal.toCotangent_eq_zero _ xm).mp h)
  let L : Submodule (ResidueField R) (CotangentSpace R) := (ResidueField R) ∙ v
  have hW : Module.finrank (ResidueField R) (CotangentSpace R ⧸ L) = d := by
    have h1 := Submodule.finrank_quotient_add_finrank L
    rw [finrank_span_singleton hv, hV] at h1
    omega
  let b := Module.finBasisOfFinrankEq (ResidueField R) (CotangentSpace R ⧸ L) hW
  have hsurj : Function.Surjective
      (fun z : maximalIdeal R => L.mkQ ((maximalIdeal R).toCotangent z)) :=
    (Submodule.mkQ_surjective L).comp (Ideal.toCotangent_surjective _)
  choose ym hym using fun i => hsurj (b i)
  refine ⟨fun i => (ym i : R), ?_⟩
  let s : Set (maximalIdeal R) := insert xm (Set.range ym)
  have hspanV : Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent '' s) = ⊤ := by
    set N := Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent '' s) with hN
    have hLN : L ≤ N := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨xm, Set.mem_insert _ _, rfl⟩
    have htop : N.map L.mkQ = ⊤ := by
      rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [← hym i]
      exact Submodule.mem_map_of_mem
        (Submodule.subset_span ⟨ym i, Set.mem_insert_of_mem _ ⟨i, rfl⟩, rfl⟩)
    rw [eq_top_iff]
    intro w _
    have hw : L.mkQ w ∈ N.map L.mkQ := htop ▸ Submodule.mem_top
    obtain ⟨n, hn, hnw⟩ := Submodule.mem_map.mp hw
    have hwn : w - n ∈ L := (Submodule.Quotient.eq L).mp hnw.symm
    have := N.add_mem (hLN hwn) hn
    rwa [sub_add_cancel] at this
  have hspanR : Submodule.span R s = ⊤ := CotangentSpace.span_image_eq_top_iff.mp hspanV
  have hmap := congrArg (Submodule.map (maximalIdeal R).subtype) hspanR
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at hmap
  change Submodule.span R _ = _
  convert hmap using 2
  rw [Set.image_insert_eq, ← Set.range_comp]
  rfl

private theorem regularDomain_aux : ∀ (d : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R],
    ringKrullDim R = d → IsDomain R := by
  intro d
  induction d with
  | zero =>
    intro R _ _ hR
    have h0 : (maximalIdeal R).spanFinrank = 0 := by
      have := _root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
      rw [hR] at this
      exact_mod_cast this
    have hbot : maximalIdeal R = ⊥ :=
      (Submodule.spanFinrank_eq_zero_iff_eq_bot (maximalIdeal R).fg_of_isNoetherianRing).mp h0
    exact (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hbot).isDomain
  | succ d ih =>
    intro R _ _ hR
    classical
    have hd0 : ringKrullDim R ≠ 0 := by
      rw [hR]
      exact_mod_cast Nat.succ_ne_zero d
    obtain ⟨x, hx, hx2, hxP⟩ := regularDomain_exists_avoid R hd0
    have hsf : (maximalIdeal R).spanFinrank = d + 1 := by
      have := _root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
      rw [hR] at this
      exact_mod_cast this
    obtain ⟨y, hy⟩ := regularDomain_exists_gens R hsf hx hx2
    set I := Ideal.span ({x} : Set R) with hI
    have hIm : I ≤ maximalIdeal R := (Ideal.span_singleton_le_iff_mem _).mpr hx
    have hItop : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hIm
    have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hItop
    have : IsLocalRing (R ⧸ I) :=
      .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have hmq : maximalIdeal (R ⧸ I) =
        Ideal.span (Set.range fun i => Ideal.Quotient.mk I (y i)) := by
      rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective, ← hy,
        Ideal.map_span, Set.image_insert_eq,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x),
        Ideal.span_insert_zero, ← Set.range_comp]
      rfl
    have hle : (maximalIdeal (R ⧸ I)).spanFinrank ≤ d := by
      rw [hmq]
      have hfs : (Set.range fun i => Ideal.Quotient.mk I (y i)) =
          ↑(Finset.univ.image fun i => Ideal.Quotient.mk I (y i)) := by
        simp
      calc _ ≤ (Set.range fun i => Ideal.Quotient.mk I (y i)).ncard :=
            Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)
        _ = (Finset.univ.image fun i => Ideal.Quotient.mk I (y i)).card := by
            rw [hfs, Set.ncard_coe_finset]
        _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
        _ = d := by simp
    have hdimle : ringKrullDim (R ⧸ I) ≤ d :=
      (ringKrullDim_le_spanFinrank_maximalIdeal (R ⧸ I)).trans (by exact_mod_cast hle)
    have hdimge : ringKrullDim R ≤ ringKrullDim (R ⧸ I) + 1 := by
      have := ringKrullDim_le_ringKrullDim_quotSMulTop_succ (R := R) hx
      have hsm : x • (⊤ : Ideal R) = I := by
        rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
      rwa [hsm] at this
    have hdim : ringKrullDim (R ⧸ I) = d := by
      rw [hR] at hdimge
      generalize ringKrullDim (R ⧸ I) = e at hdimle hdimge ⊢
      induction e using WithBot.recBotCoe with
      | bot => simp at hdimge
      | coe e =>
        induction e using ENat.recTopCoe with
        | top =>
          have h' : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((d : ℕ∞) : WithBot ℕ∞) := by exact_mod_cast hdimle
          have h'' : (⊤ : ℕ∞) ≤ (d : ℕ∞) := WithBot.coe_le_coe.mp h'
          exact absurd h'' (by simp)
        | coe k =>
          norm_cast at hdimle hdimge ⊢
          omega
    have : IsRegularLocalRing (R ⧸ I) :=
      _root_.IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (by rw [hdim]; exact_mod_cast hle)
    have := ih (R ⧸ I) hdim
    have hIprime : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp inferInstance
    obtain ⟨P, hP, hPI⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal R) ≤ I)
    have hPprime : P.IsPrime := hP.1.1
    have hxP' : x ∉ P := hxP P hP
    have hPle : P ≤ I • P := by
      intro z hz
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hPI hz)
      have hax : a * x ∈ P := by rw [ha]; exact hz
      have haP : a ∈ P := (hPprime.mem_or_mem hax).resolve_right hxP'
      rw [← ha, mul_comm, smul_eq_mul]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) haP
    have hPbot : P = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I P P.fg_of_isNoetherianRing hPle
        (hIm.trans (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge)
    have : (⊥ : Ideal R).IsPrime := hPbot ▸ hPprime
    exact IsDomain.of_bot_isPrime R

theorem IsRegularLocalRing.isDomain_of_charP (R : Type*) [CommRing R] [IsRegularLocalRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] : IsDomain R :=
  regularDomain_aux _ R (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm

section Unmixed

variable {D : Type*} [CommRing D] [IsLocalRing D] [IsNoetherianRing D] {n : ℕ}
  {φ : MvPowerSeries (Fin n) (ResidueField D) →+* D}

theorem unmixed_isTorsionFreeVia (hφ : IsProjection D φ) (htf : IsTorsionFreeVia D φ) {m : ℕ}
    {φ' : MvPowerSeries (Fin m) (ResidueField D) →+* D} (hφ' : IsProjection D φ') :
    IsTorsionFreeVia D φ' := by
  intro a d had
  by_contra hne
  obtain ⟨ha, hd⟩ := not_or.mp hne
  set A : Ideal D := (⊥ : Submodule D D).colon {d} with hA
  have hmemA : ∀ r, r ∈ A ↔ r * d = 0 := fun r => by
    simp [A, Submodule.mem_colon_singleton]
  have hfin : ((Ideal.Quotient.mk A).comp φ).Finite :=
    (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp hφ.finite
  have hinj : Function.Injective ((Ideal.Quotient.mk A).comp φ) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, hmemA] at hv
    exact (htf v d hv).resolve_right hd
  have hfin' : ((Ideal.Quotient.mk A).comp φ').Finite :=
    (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp hφ'.finite
  have hker : RingHom.ker ((Ideal.Quotient.mk A).comp φ') ≠ ⊥ := by
    intro h
    apply ha
    have hmem : a ∈ RingHom.ker ((Ideal.Quotient.mk A).comp φ') := by
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, hmemA]
      exact had
    rw [h] at hmem
    exact hmem
  have h1 := cohen_ringKrullDim_eq_of_finite _ hfin hinj
  have h2 := cohen_ringKrullDim_lt_of_finite _ hfin' hker
  have e1 := cohen_ringKrullDim_eq_of_finite φ hφ.finite hφ.injective
  have e2 := cohen_ringKrullDim_eq_of_finite φ' hφ'.finite hφ'.injective
  rw [cohen_ringKrullDim_mvPowerSeries_fin] at e1 e2 h1
  rw [← h1, e1, ← e2] at h2
  exact lt_irrefl _ h2

theorem unmixed_ringKrullDim (hφ : IsProjection D φ) (htf : IsTorsionFreeVia D φ) :
    ringKrullDim D = n := by
  rw [← cohen_ringKrullDim_eq_of_finite φ hφ.finite hφ.injective,
    cohen_ringKrullDim_mvPowerSeries_fin]

theorem unmixed_ringKrullDim_quotient (hφ : IsProjection D φ) (htf : IsTorsionFreeVia D φ)
    (y : Ideal D) (hy : y ∈ associatedPrimes D D) : ringKrullDim (D ⧸ y) = n := by
  obtain ⟨hyp, g, hg⟩ := isAssociatedPrime_iff.mp hy
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply hyp.ne_top
    rw [hg, eq_top_iff]
    intro r _
    rw [Submodule.mem_colon_singleton]
    simp
  have hfin : ((Ideal.Quotient.mk y).comp φ).Finite :=
    (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp hφ.finite
  have hinj : Function.Injective ((Ideal.Quotient.mk y).comp φ) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, hg, Submodule.mem_colon_singleton,
      Submodule.mem_bot, smul_eq_mul] at hv
    exact (htf v g hv).resolve_right hg0
  rw [← cohen_ringKrullDim_eq_of_finite _ hfin hinj, cohen_ringKrullDim_mvPowerSeries_fin]

end Unmixed

theorem IsRegularLocalRing.isDomain (R : Type u) [CommRing R] [IsRegularLocalRing R] : IsDomain R :=
  regularDomain_aux _ R (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm

end LargeCharacteristic

end
