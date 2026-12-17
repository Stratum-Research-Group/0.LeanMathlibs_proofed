import Mathlib
import LargeCharacteristic.StatementExcellent
import LargeCharacteristic.Mixed.CohenRing
import LargeCharacteristic.Mixed.RegularMixed
import LargeCharacteristic.Mixed.CohenStructure
import LargeCharacteristic.Excellent.CompletionFacts
import LargeCharacteristic.CharZero.CompletionFacts

noncomputable section

universe u

namespace LargeCharacteristic.Mixed

open IsLocalRing

def HasHeightFormula (R : Type*) [CommRing R] : Prop :=
  ∀ P : Ideal R, P.IsPrime → (P.height : WithBot ℕ∞) + ringKrullDim (R ⧸ P) = ringKrullDim R

private theorem completeCatenary_height_covBy {R : Type u} [CommRing R] [IsNoetherianRing R]
    (h : ∀ Q : Ideal R, ∀ _ : Q.IsPrime, HasHeightFormula (Localization.AtPrime Q))
    {x y : PrimeSpectrum R} (hxy : x ⋖ y) : y.asIdeal.height = x.asIdeal.height + 1 := by
  classical
  have hPQ : x.asIdeal < y.asIdeal := hxy.lt
  refine le_antisymm ?_ (Ideal.height_add_one_le_of_lt_of_isPrime hPQ)
  let Q := y.asIdeal
  let L := Localization.AtPrime Q
  let P' : Ideal L := x.asIdeal.map (algebraMap R L)
  have hdisj : Disjoint (Q.primeCompl : Set R) x.asIdeal := by
    rw [Set.disjoint_left]
    intro a ha hx
    exact ha (hPQ.le hx)
  have hP' : P'.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl L x.asIdeal x.isPrime hdisj
  have hunder : P'.under R = x.asIdeal :=
    IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl L x.isPrime hdisj
  have hf := h Q y.isPrime P' hP'
  have hhP : P'.height = x.asIdeal.height := by
    rw [← IsLocalization.height_under Q.primeCompl P', hunder]
  have hdimL : ringKrullDim L = Q.height := IsLocalization.AtPrime.ringKrullDim_eq_height Q L
  have hq : ringKrullDim (L ⧸ P') ≤ 1 := by
    rw [ringKrullDim_quotient]
    refine Order.krullDim_le_one_iff.mpr fun z => ?_
    by_contra hz
    rw [not_or] at hz
    obtain ⟨a, ha⟩ := not_isMin_iff.mp hz.1
    obtain ⟨b, hb⟩ := not_isMax_iff.mp hz.2
    have h1 : x.asIdeal ≤ a.1.asIdeal.under R := by
      rw [← hunder]
      exact Ideal.comap_mono (fun w hw => a.2 hw)
    have h2 : a.1.asIdeal.under R < z.1.asIdeal.under R := by
      rw [lt_iff_le_not_ge, IsLocalization.under_le_under_iff (M := Q.primeCompl),
        IsLocalization.under_le_under_iff (M := Q.primeCompl)]
      exact lt_iff_le_not_ge.mp (show a.1.asIdeal < z.1.asIdeal from ha)
    have h3 : z.1.asIdeal.under R < b.1.asIdeal.under R := by
      rw [lt_iff_le_not_ge, IsLocalization.under_le_under_iff (M := Q.primeCompl),
        IsLocalization.under_le_under_iff (M := Q.primeCompl)]
      exact lt_iff_le_not_ge.mp (show z.1.asIdeal < b.1.asIdeal from hb)
    have h4 : b.1.asIdeal.under R ≤ Q := by
      have hm : b.1.asIdeal ≤ IsLocalRing.maximalIdeal L :=
        IsLocalRing.le_maximalIdeal b.1.isPrime.ne_top
      calc b.1.asIdeal.under R ≤ (IsLocalRing.maximalIdeal L).under R := Ideal.comap_mono hm
        _ = Q := IsLocalization.AtPrime.under_maximalIdeal L Q
    let w : PrimeSpectrum R := ⟨z.1.asIdeal.under R, Ideal.comap_isPrime _ _⟩
    exact hxy.2 (c := w) (show x.asIdeal < w.asIdeal from lt_of_le_of_lt h1 h2)
      (show w.asIdeal < y.asIdeal from lt_of_lt_of_le h3 h4)
  have hle : (Q.height : WithBot ℕ∞) ≤ ((x.asIdeal.height + 1 : ℕ∞) : WithBot ℕ∞) := by
    have hq' : ringKrullDim (L ⧸ P') ≤ ((1 : ℕ∞) : WithBot ℕ∞) := by exact_mod_cast hq
    rw [← hdimL, ← hf, hhP, WithBot.coe_add]
    gcongr
  exact WithBot.coe_le_coe.mp hle

theorem completeCatenary_isCatenaryRing_of_localization {R : Type u} [CommRing R]
    [IsNoetherianRing R]
    (h : ∀ Q : Ideal R, ∀ _ : Q.IsPrime, HasHeightFormula (Localization.AtPrime Q)) :
    IsCatenaryRing R := by
  intro s t hh hl hs ht
  have key : ∀ u : LTSeries (PrimeSpectrum R), (∀ i : Fin u.length, u i.castSucc ⋖ u i.succ) →
      u.last.asIdeal.height = u.head.asIdeal.height + u.length := by
    intro u hu
    suffices hk : ∀ k (hk : k ≤ u.length),
        (u ⟨k, Nat.lt_succ_of_le hk⟩).asIdeal.height = u.head.asIdeal.height + k from
      hk u.length le_rfl
    intro k
    induction k with
    | zero => intro _; simp [RelSeries.head]
    | succ k ih =>
      intro hk
      have hc := completeCatenary_height_covBy h (hu ⟨k, hk⟩)
      simp only [Fin.castSucc_mk, Fin.succ_mk] at hc
      rw [hc, ih (Nat.le_of_succ_le hk)]
      push_cast
      ring
  have hs' := key s hs
  have ht' := key t ht
  rw [hh, hl] at hs'
  rw [hs'] at ht'
  have hfin : t.head.asIdeal.height ≠ ⊤ := Ideal.height_ne_top t.head.isPrime.ne_top
  have := (WithTop.add_left_cancel hfin ht')
  exact Nat.cast_injective this

private theorem completeCatenary_covBy_comap {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) {x y : PrimeSpectrum B} (h : x ⋖ y) :
    PrimeSpectrum.comap f x ⋖ PrimeSpectrum.comap f y := by
  have hmono : StrictMono (PrimeSpectrum.comap f) := RingHom.strictMono_comap_of_surjective hf
  have hlt : ∀ a b : PrimeSpectrum B,
      PrimeSpectrum.comap f a < PrimeSpectrum.comap f b → a < b := by
    intro a b hab
    refine lt_of_le_of_ne ?_ ?_
    · have hle : Ideal.comap f a.asIdeal ≤ Ideal.comap f b.asIdeal := hab.le
      have := Ideal.map_mono (f := f) hle
      rwa [Ideal.map_comap_of_surjective f hf, Ideal.map_comap_of_surjective f hf] at this
    · rintro rfl
      exact hab.ne rfl
  refine ⟨hmono h.lt, fun z hxz hzy => ?_⟩
  have hker : RingHom.ker f ≤ z.asIdeal := by
    refine le_trans ?_ hxz.le
    intro a ha
    show a ∈ Ideal.comap f x.asIdeal
    rw [Ideal.mem_comap, RingHom.mem_ker.mp ha]
    exact x.asIdeal.zero_mem
  let z' : PrimeSpectrum B := ⟨z.asIdeal.map f, Ideal.map_isPrime_of_surjective hf hker⟩
  have hz : PrimeSpectrum.comap f z' = z := by
    ext1
    show Ideal.comap f (z.asIdeal.map f) = z.asIdeal
    rw [Ideal.comap_map_of_surjective' f hf, sup_eq_left.mpr hker]
  rw [← hz] at hxz hzy
  exact h.2 (hlt _ _ hxz) (hlt _ _ hzy)

theorem completeCatenary_isCatenaryRing_of_surjective {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) (hA : IsCatenaryRing A) : IsCatenaryRing B := by
  intro s t hh hl hs ht
  have hmono : StrictMono (PrimeSpectrum.comap f) := RingHom.strictMono_comap_of_surjective hf
  have key := hA (s.map _ hmono) (t.map _ hmono) (by simp [hh]) (by simp [hl])
    (fun i => completeCatenary_covBy_comap f hf (hs i))
    (fun i => completeCatenary_covBy_comap f hf (ht i))
  simpa using key

private theorem completeCatenary_height_add_le {R : Type*} [CommRing R] (P : Ideal R) [hP : P.IsPrime] :
    (P.height : WithBot ℕ∞) + ringKrullDim (R ⧸ P) ≤ ringKrullDim R := by
  let x : PrimeSpectrum R := ⟨P, hP⟩
  have h1 : ringKrullDim (R ⧸ P) = Order.coheight x := by
    rw [ringKrullDim_quotient, Order.coheight_eq_krullDim_Ici]
    have : PrimeSpectrum.zeroLocus (R := R) (P : Set R) = Set.Ici x := by
      ext z
      simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Set.mem_Ici]
      rfl
    rw [this]
  have h2 : P.height = Order.height x := PrimeSpectrum.height_eq_orderHeight x
  have : Nonempty (PrimeSpectrum R) := ⟨x⟩
  rw [h1, h2]
  show ((Order.height x : ℕ∞) : WithBot ℕ∞) + ((Order.coheight x : ℕ∞) : WithBot ℕ∞) ≤
    Order.krullDim (PrimeSpectrum R)
  rw [Order.krullDim_eq_iSup_height_add_coheight_of_nonempty, ← WithBot.coe_add]
  exact WithBot.coe_le_coe.mpr (le_iSup (fun a => Order.height a + Order.coheight a) x)

private theorem completeCatenary_exists_sop (A : Type*) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] :
    ∃ (s : Set A) (N : ℕ), (s.encard : WithBot ℕ∞) ≤ ringKrullDim A ∧ s ⊆ maximalIdeal A ∧
      maximalIdeal A ^ N ≤ Ideal.span s := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℕ∞) = (maximalIdeal A).height :=
    ENat.ne_top_iff_exists.mp (Ideal.height_ne_top (maximalIdeal.isMaximal A).ne_top)
  obtain ⟨J, hJm, hJrank, hJht⟩ :=
    exists_spanRank_le_and_le_height_of_le_height (maximalIdeal A) k hk.le
  have hJfg : J.FG := IsNoetherian.noetherian J
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_set_encard_eq_spanFinrank hJfg
  have hsk : s.encard ≤ k := by
    rw [hs]
    exact_mod_cast (Submodule.FG.spanRank_le_iff hJfg k).mp hJrank
  have hrad : maximalIdeal A ≤ J.radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro q ⟨hJq, hq⟩
    have hqm : q ≤ maximalIdeal A := IsLocalRing.le_maximalIdeal hq.ne_top
    have hq' : q = maximalIdeal A :=
      Ideal.eq_of_le_of_height_le q hqm (by rw [← hk]; exact hJht.trans (Ideal.height_mono hJq))
    exact hq'.ge
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad
    (maximalIdeal A).fg_of_isNoetherianRing
  have hspan' : Ideal.span s = J := hspan
  refine ⟨s, N, ?_, ?_, hspan' ▸ hN⟩
  · rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hk]
    exact_mod_cast hsk
  · intro a ha
    exact hJm (hspan' ▸ Ideal.subset_span ha)

private theorem completeCatenary_comap_maximalIdeal {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (f : A →+* B) (hf : Function.Surjective f) :
    (maximalIdeal B).comap f = maximalIdeal A :=
  IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective f hf)

theorem completeCatenary_hasHeightFormula_of_completion {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (h : HasHeightFormula (AdicCompletion (maximalIdeal R) R)) :
    HasHeightFormula R := by
  intro P hP
  refine le_antisymm (completeCatenary_height_add_le P) ?_
  have hDn : IsNoetherianRing (AdicCompletion (maximalIdeal R) R) :=
    LargeCharacteristic.Excellent.completionFacts_isNoetherianRing R
  have hPm : P.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) ≤
      maximalIdeal (AdicCompletion (maximalIdeal R) R) := by
    rw [AdicCompletion.maximalIdeal_eq_map]
    exact Ideal.map_mono (IsLocalRing.le_maximalIdeal hP.ne_top)
  obtain ⟨y, hy, -⟩ := Ideal.exists_minimalPrimes_le hPm
  have hyP : y.IsPrime := hy.1.1
  have hPy : P.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) ≤ y := hy.1.2
  have hunder : y.under R = P := by
    have hle : P ≤ y.under R := Ideal.map_le_iff_le_comap.mp hPy
    have : y.LiesOver (y.under R) := ⟨rfl⟩
    obtain ⟨y', hy'y, hy'p, hy'o⟩ :=
      Ideal.exists_ideal_le_liesOver_of_le (p := P) (q := y.under R) y hle
    have hyy' : y ≤ y' := hy.2 ⟨hy'p, Ideal.map_le_iff_le_comap.mpr hy'o.over.le⟩ hy'y
    rw [le_antisymm hyy' hy'y]
    exact hy'o.over.symm
  have : y.LiesOver P := ⟨hunder.symm⟩
  have hht : y.height = P.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown P y]
    have hmin : y.map (Ideal.Quotient.mk (P.map (algebraMap R (AdicCompletion (maximalIdeal R) R))))
        ∈ minimalPrimes (AdicCompletion (maximalIdeal R) R ⧸
          P.map (algebraMap R (AdicCompletion (maximalIdeal R) R))) := by
      rw [Ideal.minimalPrimes_eq_comap] at hy
      obtain ⟨q, hq, hqy⟩ := hy
      rw [← hqy, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
      exact hq
    have : (y.map (Ideal.Quotient.mk
        (P.map (algebraMap R (AdicCompletion (maximalIdeal R) R))))).IsPrime := hmin.1.1
    rw [Ideal.height_eq_zero_iff.mpr hmin, add_zero]
  have hdim : ringKrullDim (AdicCompletion (maximalIdeal R) R ⧸ y) ≤ ringKrullDim (R ⧸ P) := by
    have hPloc : IsLocalRing (R ⧸ P) :=
      .of_surjective' (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
    obtain ⟨s, N, hs, hsm, hN⟩ := completeCatenary_exists_sop (R ⧸ P)
    let φ : R ⧸ P →+* AdicCompletion (maximalIdeal R) R ⧸ y :=
      Ideal.Quotient.lift P ((Ideal.Quotient.mk y).comp (algebraMap R _)) (fun a ha => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact hPy (Ideal.mem_map_of_mem _ ha))
    have hφ : ∀ r : R, φ (Ideal.Quotient.mk P r) = Ideal.Quotient.mk y (algebraMap R _ r) :=
      fun r => Ideal.Quotient.lift_mk _ _ _
    have : Nontrivial (AdicCompletion (maximalIdeal R) R ⧸ y) :=
      Ideal.Quotient.nontrivial_iff.mpr hyP.ne_top
    have hloc : IsLocalRing (AdicCompletion (maximalIdeal R) R ⧸ y) :=
      .of_surjective' (Ideal.Quotient.mk y) Ideal.Quotient.mk_surjective
    have hcR := completeCatenary_comap_maximalIdeal (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
    have hcD := completeCatenary_comap_maximalIdeal (Ideal.Quotient.mk y) Ideal.Quotient.mk_surjective
    have hmR : (maximalIdeal R).map (Ideal.Quotient.mk P) ≤ maximalIdeal (R ⧸ P) :=
      Ideal.map_le_iff_le_comap.mpr hcR.ge
    have himg : ∀ r ∈ maximalIdeal R, φ (Ideal.Quotient.mk P r) ∈
        maximalIdeal (AdicCompletion (maximalIdeal R) R ⧸ y) := by
      intro r hr
      rw [hφ, ← Ideal.mem_comap, hcD, AdicCompletion.maximalIdeal_eq_map]
      exact Ideal.mem_map_of_mem _ hr
    let s' : Set (AdicCompletion (maximalIdeal R) R ⧸ y) := φ '' s
    have hs'm : s' ⊆ maximalIdeal (AdicCompletion (maximalIdeal R) R ⧸ y) := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hr : r ∈ maximalIdeal R := by rw [← hcR]; exact hsm hx
      exact himg r hr
    let π : AdicCompletion (maximalIdeal R) R →+*
        (AdicCompletion (maximalIdeal R) R ⧸ y) ⧸ Ideal.span s' :=
      (Ideal.Quotient.mk (Ideal.span s')).comp (Ideal.Quotient.mk y)
    have hπ : Function.Surjective π :=
      Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    have hnil : ∀ q : Ideal ((AdicCompletion (maximalIdeal R) R ⧸ y) ⧸ Ideal.span s'), q.IsPrime →
        maximalIdeal (AdicCompletion (maximalIdeal R) R) ≤ q.comap π := by
      intro q hq
      have hqc : (q.comap π).IsPrime := Ideal.comap_isPrime π q
      refine hqc.le_of_pow_le (n := N) ?_
      rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow, Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, Ideal.mem_comap]
      have h1 : Ideal.Quotient.mk P r ∈ maximalIdeal (R ⧸ P) ^ N := by
        have := Ideal.mem_map_of_mem (Ideal.Quotient.mk P) hr
        rw [Ideal.map_pow] at this
        exact Ideal.pow_right_mono hmR N this
      have h2 : φ (Ideal.Quotient.mk P r) ∈ Ideal.span s' := by
        have := Ideal.mem_map_of_mem φ (hN h1)
        rwa [Ideal.map_span] at this
      have h3 : π (algebraMap R _ r) = 0 := by
        show Ideal.Quotient.mk (Ideal.span s') (Ideal.Quotient.mk y (algebraMap R _ r)) = 0
        rw [← hφ, Ideal.Quotient.eq_zero_iff_mem]
        exact h2
      rw [h3]
      exact q.zero_mem
    have hB : ringKrullDim ((AdicCompletion (maximalIdeal R) R ⧸ y) ⧸ Ideal.span s') ≤ 0 := by
      refine Order.krullDim_nonpos_iff_forall_isMax.mpr fun q q' _ => ?_
      have h1 := hnil q.asIdeal q.isPrime
      have h2 : q'.asIdeal.comap π ≤ maximalIdeal (AdicCompletion (maximalIdeal R) R) :=
        IsLocalRing.le_maximalIdeal (Ideal.comap_isPrime π q'.asIdeal).ne_top
      show q'.asIdeal ≤ q.asIdeal
      have := Ideal.map_mono (f := π) (h2.trans h1)
      rwa [Ideal.map_comap_of_surjective π hπ, Ideal.map_comap_of_surjective π hπ] at this
    have henc : s'.encard ≤ s.encard := Set.encard_image_le φ s
    calc ringKrullDim (AdicCompletion (maximalIdeal R) R ⧸ y)
        = (maximalIdeal (AdicCompletion (maximalIdeal R) R ⧸ y)).height :=
          IsLocalRing.maximalIdeal_height_eq_ringKrullDim.symm
      _ ≤ ringKrullDim ((AdicCompletion (maximalIdeal R) R ⧸ y) ⧸ Ideal.span s') + s'.encard :=
          Ideal.height_le_ringKrullDim_quotient_add_encard s' hs'm
      _ ≤ 0 + (s.encard : WithBot ℕ∞) := add_le_add hB (by exact_mod_cast henc)
      _ ≤ ringKrullDim (R ⧸ P) := by rw [zero_add]; exact hs
  calc ringKrullDim R = ringKrullDim (AdicCompletion (maximalIdeal R) R) :=
        (LargeCharacteristic.Excellent.completionFacts_ringKrullDim R).symm
    _ = (y.height : WithBot ℕ∞) + ringKrullDim (AdicCompletion (maximalIdeal R) R ⧸ y) :=
        (h y hyP).symm
    _ ≤ (P.height : WithBot ℕ∞) + ringKrullDim (R ⧸ P) := by
        rw [hht]
        exact add_le_add le_rfl hdim

theorem completeCatenary_hasHeightFormula_mvPowerSeries_field (κ : Type*) [Field κ] (n : ℕ) :
    HasHeightFormula (MvPowerSeries (Fin n) κ) := by
  intro P hP
  rw [LargeCharacteristic.mvPowerSeries_height_add_ringKrullDim_quotient (k := κ) (Fin n) P,
    LargeCharacteristic.ringKrullDim_mvPowerSeries]

theorem completeCatenary_hasHeightFormula_mvPowerSeries_cohen {p : ℕ} [Fact p.Prime]
    {C : Type*} [CommRing C] (hC : IsCohenRing p C) (n : ℕ) :
    HasHeightFormula (MvPowerSeries (Fin n) C) := by
  intro P hP
  rw [regularMixed_height_add_ringKrullDim hC n P, regularMixed_ringKrullDim hC n]

theorem completeCatenary_completion_equiv_field (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (h : ringChar R = ringChar (ResidueField R)) :
    ∃ (κ : Type u) (_ : Field κ) (n : ℕ),
      Nonempty (AdicCompletion (maximalIdeal R) R ≃+* MvPowerSeries (Fin n) κ) := by
  classical
  have : IsNoetherianRing (AdicCompletion (maximalIdeal R) R) :=
    LargeCharacteristic.Excellent.completionFacts_isNoetherianRing R
  have hreg : IsRegularLocalRing (AdicCompletion (maximalIdeal R) R) :=
    (LargeCharacteristic.Excellent.completionFacts_isRegularLocalRing_iff R).mpr inferInstance
  let e : ResidueField R ≃+* ResidueField (AdicCompletion (maximalIdeal R) R) :=
    RingEquiv.ofBijective _ (AdicCompletion.residueField_map_bijective R)
  have hinj : Function.Injective (algebraMap R (AdicCompletion (maximalIdeal R) R)) := by
    intro a b hab
    apply AdicCompletion.of_injective (maximalIdeal R) R
    simpa [AdicCompletion.algebraMap_apply] using hab
  rcases CharP.char_is_prime_or_zero (ResidueField R) (ringChar (ResidueField R)) with hp | h0
  · have : Fact (ringChar (ResidueField R)).Prime := ⟨hp⟩
    have : CharP R (ringChar (ResidueField R)) := h ▸ ringChar.charP R
    have : CharP (AdicCompletion (maximalIdeal R) R) (ringChar (ResidueField R)) :=
      charP_of_injective_algebraMap hinj _
    have : CharP (ResidueField (AdicCompletion (maximalIdeal R) R)) (ringChar (ResidueField R)) :=
      charP_of_injective_ringHom e.injective _
    obtain ⟨n, -, ⟨φ⟩⟩ := LargeCharacteristic.exists_ringEquiv_mvPowerSeries_of_isRegularLocalRing
      (p := ringChar (ResidueField R)) (AdicCompletion (maximalIdeal R) R)
    exact ⟨ResidueField (AdicCompletion (maximalIdeal R) R), inferInstance, n, ⟨φ.symm⟩⟩
  · have : CharP (ResidueField R) 0 := h0 ▸ ringChar.charP _
    have : CharP (ResidueField (AdicCompletion (maximalIdeal R) R)) 0 :=
      charP_of_injective_ringHom e.injective 0
    have : CharZero (ResidueField (AdicCompletion (maximalIdeal R) R)) :=
      CharP.charP_to_charZero _
    obtain ⟨n, -, ⟨φ⟩⟩ := LargeCharacteristic.CharZero.exists_ringEquiv_mvPowerSeries_of_isRegularLocalRing
      (AdicCompletion (maximalIdeal R) R)
    exact ⟨ResidueField (AdicCompletion (maximalIdeal R) R), inferInstance, n, ⟨φ.symm⟩⟩

theorem completeCatenary_completion_equiv_cohen {p : ℕ} [Fact p.Prime] (R : Type u)
    [CommRing R] [IsRegularLocalRing R] [CharP (ResidueField R) p] (hp0 : (p : R) ≠ 0)
    (hp : (p : R) ∉ maximalIdeal R ^ 2) :
    ∃ (C : Type u) (_ : CommRing C) (n : ℕ), IsCohenRing p C ∧
      Nonempty (AdicCompletion (maximalIdeal R) R ≃+* MvPowerSeries (Fin n) C) := by
  classical
  have : IsNoetherianRing (AdicCompletion (maximalIdeal R) R) :=
    LargeCharacteristic.Excellent.completionFacts_isNoetherianRing R
  have hreg : IsRegularLocalRing (AdicCompletion (maximalIdeal R) R) :=
    (LargeCharacteristic.Excellent.completionFacts_isRegularLocalRing_iff R).mpr inferInstance
  let e : ResidueField R ≃+* ResidueField (AdicCompletion (maximalIdeal R) R) :=
    RingEquiv.ofBijective _ (AdicCompletion.residueField_map_bijective R)
  have : CharP (ResidueField (AdicCompletion (maximalIdeal R) R)) p :=
    charP_of_injective_ringHom e.injective p
  have hpD : (p : AdicCompletion (maximalIdeal R) R) ∉ maximalIdeal (AdicCompletion (maximalIdeal R) R) ^ 2 := by
    intro hmem
    apply hp
    rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow] at hmem
    have h1 : (p : R) ∈ ((maximalIdeal R ^ 2).map
        (algebraMap R (AdicCompletion (maximalIdeal R) R))).comap (algebraMap R _) := by
      rw [Ideal.mem_comap, map_natCast]
      exact hmem
    rwa [LargeCharacteristic.flatLocal_comap_map_eq] at h1
  have hpm : (p : AdicCompletion (maximalIdeal R) R) ∈ maximalIdeal (AdicCompletion (maximalIdeal R) R) :=
    (IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_natCast, CharP.cast_eq_zero])
  obtain ⟨d, g, hd, hg⟩ :=
    LargeCharacteristic.IsRegularLocalRing.exists_span_eq_maximalIdeal (AdicCompletion (maximalIdeal R) R)
  have hpm' := hpm
  rw [← hg] at hpm'
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hpm'
  obtain ⟨j, hj⟩ : ∃ j, IsUnit (a j) := by
    by_contra hcon
    push Not at hcon
    apply hpD
    rw [← ha, pow_two]
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul ?_ ?_
    · exact (IsLocalRing.mem_maximalIdeal _).mpr (hcon i)
    · rw [← hg]
      exact Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨e', rfl⟩ : ∃ e', d = e' + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; exact Fin.elim0 j)
  let t : Fin e' → AdicCompletion (maximalIdeal R) R := fun i => g (j.succAbove i)
  have ht : Ideal.span (insert ((p : ℕ) : AdicCompletion (maximalIdeal R) R) (Set.range t)) =
      maximalIdeal (AdicCompletion (maximalIdeal R) R) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro x (rfl | ⟨i, rfl⟩)
      · exact hpm
      · rw [← hg]
        exact Ideal.subset_span ⟨_, rfl⟩
    · rw [← hg, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hij : i = j
      · subst hij
        rw [Fin.sum_univ_succAbove _ i] at ha
        have hgi : g i = hj.unit⁻¹ * ((p : AdicCompletion (maximalIdeal R) R) -
            ∑ k : Fin e', a (i.succAbove k) * t k) := by
          rw [← ha]
          simp only [smul_eq_mul, t, add_sub_cancel_right, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
        rw [hgi]
        refine Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert _ _)) ?_)
        exact Ideal.sum_mem _ fun k _ =>
          Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨k, rfl⟩))
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
        exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨k, rfl⟩)
  obtain ⟨C, _, ψ, hC, hψ, -⟩ :=
    LargeCharacteristic.Mixed.cohenStructure_exists_surjective_of_span p
      (AdicCompletion (maximalIdeal R) R) t ht
  have : IsRegularLocalRing (MvPowerSeries (Fin e') C) := regularMixed_isRegularLocalRing hC e'
  have : IsDomain (MvPowerSeries (Fin e') C) :=
    LargeCharacteristic.IsRegularLocalRing.isDomain (MvPowerSeries (Fin e') C)
  have hdimS := regularMixed_ringKrullDim hC e'
  have hker : RingHom.ker ψ = ⊥ := by
    by_contra hne
    have hlt := LargeCharacteristic.ringKrullDim_quotient_lt (RingHom.ker ψ) hne (by
      rw [hdimS]
      have : (((e' + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) < ((⊤ : ℕ∞) : WithBot ℕ∞) :=
        WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)
      exact this)
    rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hψ), hdimS, hd] at hlt
    exact lt_irrefl _ hlt
  have hinj : Function.Injective ψ := (RingHom.injective_iff_ker_eq_bot ψ).mpr hker
  exact ⟨C, inferInstance, e', hC, ⟨(RingEquiv.ofBijective ψ ⟨hinj, hψ⟩).symm⟩⟩

theorem completeCatenary_isRegularRing_mvPolynomial_field (κ : Type*) [Field κ] (n m : ℕ) :
    IsRegularRing (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)) := by
  have : IsRegularRing (MvPowerSeries (Fin n) κ) :=
    LargeCharacteristic.mvPowerSeries_isRegularRing (k := κ) (Fin n)
  infer_instance

private theorem completeCatenary_spanFinrank_le_quotient {L : Type*} [CommRing L] [IsLocalRing L]
    [IsNoetherianRing L] {x : L} (hsq : x ∈ maximalIdeal L ^ 2)
    [IsLocalRing (L ⧸ Ideal.span {x})] :
    (maximalIdeal L).spanFinrank ≤ (maximalIdeal (L ⧸ Ideal.span {x})).spanFinrank := by
  classical
  have hcB := completeCatenary_comap_maximalIdeal (Ideal.Quotient.mk (Ideal.span {x}))
    Ideal.Quotient.mk_surjective
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (maximalIdeal (L ⧸ Ideal.span {x})).fg_of_isNoetherianRing
  have hspan' : Ideal.span (s : Set (L ⧸ Ideal.span {x})) = maximalIdeal _ := hspan
  let lift : (L ⧸ Ideal.span {x}) → L := fun b => (Ideal.Quotient.mk_surjective b).choose
  have hlift : ∀ b, Ideal.Quotient.mk (Ideal.span {x}) (lift b) = b :=
    fun b => (Ideal.Quotient.mk_surjective b).choose_spec
  let t : Finset L := s.image lift
  have hmapt : (Ideal.span (t : Set L)).map (Ideal.Quotient.mk (Ideal.span {x})) =
      maximalIdeal _ := by
    rw [Ideal.map_span, ← hspan']
    congr 1
    ext b
    simp [t, hlift]
  have htm : Ideal.span (t : Set L) ≤ maximalIdeal L := by
    rw [← hcB, ← Ideal.map_le_iff_le_comap, hmapt]
  have h1 : maximalIdeal L ≤ Ideal.span (t : Set L) ⊔ maximalIdeal L • maximalIdeal L := by
    intro a ha
    have ha' : a ∈ ((Ideal.span (t : Set L)).map (Ideal.Quotient.mk (Ideal.span {x}))).comap
        (Ideal.Quotient.mk (Ideal.span {x})) := by
      rw [hmapt, hcB]
      exact ha
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker] at ha'
    have hsp : Ideal.span {x} ≤ maximalIdeal L • maximalIdeal L := by
      rw [Ideal.span_le, Set.singleton_subset_iff, Ideal.smul_eq_mul, ← pow_two]
      exact hsq
    exact sup_le_sup_left hsp _ ha'
  have hle := Submodule.le_of_le_smul_of_le_jacobson_bot
    (maximalIdeal L).fg_of_isNoetherianRing (IsLocalRing.maximalIdeal_le_jacobson _) h1
  have heq : Ideal.span (t : Set L) = maximalIdeal L := le_antisymm htm hle
  have ht : (maximalIdeal L).spanFinrank ≤ t.card := by
    rw [← heq]
    have := Submodule.spanFinrank_span_le_encard (R := L) (t : Set L)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  calc (maximalIdeal L).spanFinrank ≤ t.card := ht
    _ ≤ s.card := Finset.card_image_le
    _ = _ := hs

private theorem completeCatenary_not_mem_sq {L : Type*} [CommRing L] [IsLocalRing L]
    [IsNoetherianRing L] [IsDomain L] {x : L} (hx0 : x ≠ 0)
    (hreg : IsRegularLocalRing (L ⧸ Ideal.span {x})) : x ∉ maximalIdeal L ^ 2 := by
  intro hsq
  have hle := completeCatenary_spanFinrank_le_quotient hsq
  have hB := hreg.spanFinrank_maximalIdeal
  have hL : ringKrullDim L ≤ (maximalIdeal L).spanFinrank := ringKrullDim_le_spanFinrank_maximalIdeal L
  have hfin : ringKrullDim L < ⊤ := lt_of_le_of_lt hL
    (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _))
  have hlt := LargeCharacteristic.ringKrullDim_quotient_lt (Ideal.span {x})
    (by rwa [ne_eq, Ideal.span_singleton_eq_bot]) hfin
  have h2 : ((maximalIdeal L).spanFinrank : WithBot ℕ∞) ≤
      (maximalIdeal (L ⧸ Ideal.span {x})).spanFinrank := by exact_mod_cast hle
  rw [hB] at h2
  exact absurd (hL.trans h2) (not_le.mpr hlt)

private theorem completeCatenary_cohen_isMaximal {p : ℕ} {C : Type*} [CommRing C]
    (hC : IsCohenRing p C) : (Ideal.span {(p : C)}).IsMaximal := by
  have := hC.isLocalRing
  have h : Ideal.span {(p : C)} = maximalIdeal C := by
    ext c
    rw [IsLocalRing.mem_maximalIdeal, hC.mem_nonunits_iff]
  rw [h]
  infer_instance

private theorem completeCatenary_mvPowerSeries_quotient {C : Type*} [CommRing C] (x : C) (n : ℕ) :
    Nonempty (MvPowerSeries (Fin n) C ⧸ Ideal.span {MvPowerSeries.C x} ≃+*
      MvPowerSeries (Fin n) (C ⧸ Ideal.span {x})) := by
  classical
  let f : MvPowerSeries (Fin n) C →+* MvPowerSeries (Fin n) (C ⧸ Ideal.span {x}) :=
    MvPowerSeries.map (Ideal.Quotient.mk (Ideal.span {x}))
  have hsurj : Function.Surjective f := by
    intro g
    let ψ : MvPowerSeries (Fin n) C :=
      fun e => (Ideal.Quotient.mk_surjective (MvPowerSeries.coeff e g)).choose
    refine ⟨ψ, ?_⟩
    ext e
    rw [MvPowerSeries.coeff_map]
    exact (Ideal.Quotient.mk_surjective (MvPowerSeries.coeff e g)).choose_spec
  have hker : RingHom.ker f = Ideal.span {MvPowerSeries.C x} := by
    ext φ
    rw [RingHom.mem_ker, Ideal.mem_span_singleton']
    constructor
    · intro h
      have hc : ∀ e, ∃ a, a * x = MvPowerSeries.coeff e φ := fun e => by
        have h0 : MvPowerSeries.coeff e (f φ) = 0 := by rw [h, map_zero]
        rw [MvPowerSeries.coeff_map, Ideal.Quotient.eq_zero_iff_mem,
          Ideal.mem_span_singleton'] at h0
        exact h0
      let ψ : MvPowerSeries (Fin n) C := fun e => (hc e).choose
      refine ⟨ψ, ?_⟩
      ext e
      rw [MvPowerSeries.coeff_mul_C]
      exact (hc e).choose_spec
    · rintro ⟨a, rfl⟩
      rw [map_mul]
      have : f (MvPowerSeries.C x) = 0 := by
        rw [MvPowerSeries.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x),
          map_zero]
      rw [this, mul_zero]
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)⟩

private theorem completeCatenary_natCast_ne_zero {p : ℕ} {C : Type*} [CommRing C]
    (hC : IsCohenRing p C) (n m : ℕ) [IsDomain (MvPowerSeries (Fin n) C)]
    (Q : Ideal (MvPolynomial (Fin m) (MvPowerSeries (Fin n) C))) [Q.IsPrime] :
    ((p : ℕ) : Localization.AtPrime Q) ≠ 0 := by
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin m) (MvPowerSeries (Fin n) C))
      (Localization.AtPrime Q)) := IsLocalization.injective _ Q.primeCompl_le_nonZeroDivisors
  intro h
  apply hC.natCast_ne_zero
  have h1 : ((p : ℕ) : MvPolynomial (Fin m) (MvPowerSeries (Fin n) C)) = 0 :=
    hinj (by rw [map_natCast, h, map_zero])
  have h2 : MvPolynomial.C (σ := Fin m) (MvPowerSeries.C (σ := Fin n) (p : C)) = 0 := by
    rw [map_natCast, map_natCast]
    exact h1
  have h3 : MvPowerSeries.C (σ := Fin n) (p : C) = 0 :=
    MvPolynomial.C_injective (Fin m) _ (by rw [h2, map_zero])
  have h4 := congrArg (MvPowerSeries.coeff 0) h3
  simpa using h4

theorem completeCatenary_localization_unramified {p : ℕ} [Fact p.Prime] {C : Type*}
    [CommRing C] (hC : IsCohenRing p C) (n m : ℕ)
    (Q : Ideal (MvPolynomial (Fin m) (MvPowerSeries (Fin n) C))) [Q.IsPrime]
    (hQ : (p : MvPolynomial (Fin m) (MvPowerSeries (Fin n) C)) ∈ Q) :
    (p : Localization.AtPrime Q) ∉ maximalIdeal (Localization.AtPrime Q) ^ 2 := by
  classical
  have : IsNoetherianRing (MvPowerSeries (Fin n) C) := regularMixed_isNoetherianRing hC n
  have : IsRegularLocalRing (MvPowerSeries (Fin n) C) := regularMixed_isRegularLocalRing hC n
  have : IsDomain (MvPowerSeries (Fin n) C) := LargeCharacteristic.IsRegularLocalRing.isDomain _
  have hmax := completeCatenary_cohen_isMaximal hC
  let _ : Field (C ⧸ Ideal.span {(p : C)}) := Ideal.Quotient.field _
  obtain ⟨e1⟩ := completeCatenary_mvPowerSeries_quotient (p : C) n
  have hCp : MvPowerSeries.C (p : C) = ((p : ℕ) : MvPowerSeries (Fin n) C) := map_natCast _ p
  have hIA : Ideal.map (MvPolynomial.C (σ := Fin m)) (Ideal.span {MvPowerSeries.C (p : C)}) =
      Ideal.span {((p : ℕ) : MvPolynomial (Fin m) (MvPowerSeries (Fin n) C))} := by
    rw [Ideal.map_span, Set.image_singleton, hCp, map_natCast]
  let e2 : MvPolynomial (Fin m) (MvPowerSeries (Fin n) C) ⧸
      Ideal.span {((p : ℕ) : MvPolynomial (Fin m) (MvPowerSeries (Fin n) C))} ≃+*
      MvPolynomial (Fin m) (MvPowerSeries (Fin n) (C ⧸ Ideal.span {(p : C)})) :=
    (Ideal.quotEquivOfEq hIA.symm).trans
      ((MvPolynomial.quotientEquivQuotientMvPolynomial
        (Ideal.span {MvPowerSeries.C (p : C)})).toRingEquiv.symm.trans
        (MvPolynomial.mapEquiv (Fin m) e1))
  have hregA : IsRegularRing (MvPolynomial (Fin m) (MvPowerSeries (Fin n) C) ⧸
      Ideal.span {((p : ℕ) : MvPolynomial (Fin m) (MvPowerSeries (Fin n) C))}) := by
    have := completeCatenary_isRegularRing_mvPolynomial_field (C ⧸ Ideal.span {(p : C)}) n m
    exact IsRegularRing.of_ringEquiv e2.symm
  have hIQ : Ideal.span {((p : ℕ) : MvPolynomial (Fin m) (MvPowerSeries (Fin n) C))} ≤ Q := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hQ
  let Qb := Q.map (Ideal.Quotient.mk
    (Ideal.span {((p : ℕ) : MvPolynomial (Fin m) (MvPowerSeries (Fin n) C))}))
  have hQb : Qb.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hIQ)
  have hsub : Algebra.algebraMapSubmonoid (MvPolynomial (Fin m) (MvPowerSeries (Fin n) C) ⧸
      Ideal.span {((p : ℕ) : MvPolynomial (Fin m) (MvPowerSeries (Fin n) C))}) Q.primeCompl =
      Qb.primeCompl := by
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩ hy
      apply hs
      have h1 : s ∈ Qb.comap (Ideal.Quotient.mk
          (Ideal.span {((p : ℕ) : MvPolynomial (Fin m) (MvPowerSeries (Fin n) C))})) := hy
      rwa [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
        sup_eq_left.mpr hIQ] at h1
    · intro hy
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨s, fun hs => hy (Ideal.mem_map_of_mem _ hs), rfl⟩
  have hloc : IsLocalization Qb.primeCompl (Localization.AtPrime Q ⧸
      (Ideal.span {((p : ℕ) : MvPolynomial (Fin m) (MvPowerSeries (Fin n) C))}).map
        (algebraMap _ (Localization.AtPrime Q))) := by
    rw [← hsub]
    infer_instance
  have hregL : IsRegularLocalRing (Localization.AtPrime Q ⧸
      (Ideal.span {((p : ℕ) : MvPolynomial (Fin m) (MvPowerSeries (Fin n) C))}).map
        (algebraMap _ (Localization.AtPrime Q))) := by
    have := (isRegularRing_iff.mp hregA) Qb
    exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv Qb.primeCompl
      (Localization.AtPrime Qb) _).toRingEquiv
  have hmapI : (Ideal.span {((p : ℕ) : MvPolynomial (Fin m) (MvPowerSeries (Fin n) C))}).map
      (algebraMap _ (Localization.AtPrime Q)) = Ideal.span {((p : ℕ) : Localization.AtPrime Q)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hregL' : IsRegularLocalRing (Localization.AtPrime Q ⧸
      Ideal.span {((p : ℕ) : Localization.AtPrime Q)}) :=
    IsRegularLocalRing.of_ringEquiv (Ideal.quotEquivOfEq hmapI)
  have : IsDomain (Localization.AtPrime Q) :=
    IsLocalization.isDomain_localization Q.primeCompl_le_nonZeroDivisors
  have hp0 := completeCatenary_natCast_ne_zero hC n m Q
  exact completeCatenary_not_mem_sq hp0 hregL'

private theorem completeCatenary_surjective_of_generators {D : Type u} [CommRing D] [IsLocalRing D]
    [IsNoetherianRing D] [IsAdicComplete (maximalIdeal D) D] (ι : ResidueField D →+* D)
    (hι : ∀ c, residue D (ι c) = c) {n : ℕ} (t : Fin n → D)
    (hspan : Ideal.span (Set.range t) = maximalIdeal D)
    (Φ : MvPowerSeries (Fin n) (ResidueField D) →+* D) (hΦ : Φ.comp MvPowerSeries.C = ι)
    (hΦX : ∀ i, Φ (MvPowerSeries.X i) = t i) : Function.Surjective Φ := by
  classical
  have htm : ∀ i, t i ∈ maximalIdeal D := fun i => hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  have hfin : IsArtinianRing (D ⧸ Ideal.span (Set.range t)) := by
    rw [hspan]; show IsArtinianRing (ResidueField D); infer_instance
  have hΦfin : Φ.Finite := LargeCharacteristic.finite_of_coefficientField ι hι t htm hfin Φ hΦ hΦX
  let _ : Algebra (MvPowerSeries (Fin n) (ResidueField D)) D := Φ.toAlgebra
  have hmod : Module.Finite (MvPowerSeries (Fin n) (ResidueField D)) D := hΦfin
  have hsmul : ∀ (a : MvPowerSeries (Fin n) (ResidueField D)) (d : D), a • d = Φ a * d :=
    fun a d => Algebra.smul_def a d
  let N : Submodule (MvPowerSeries (Fin n) (ResidueField D)) D :=
    Submodule.span (MvPowerSeries (Fin n) (ResidueField D)) {1}
  have hN : (⊤ : Submodule (MvPowerSeries (Fin n) (ResidueField D)) D) ≤ N := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot
      (I := maximalIdeal (MvPowerSeries (Fin n) (ResidueField D))) Module.Finite.fg_top
      (IsLocalRing.maximalIdeal_le_jacobson _) ?_
    intro d _
    have hd : d - ι (residue D d) ∈ maximalIdeal D :=
      (IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub, hι, sub_self])
    rw [← hspan] at hd
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun D).mp hd
    have h1 : ι (residue D d) ∈ N := by
      have : ι (residue D d) =
          (MvPowerSeries.C (residue D d) : MvPowerSeries (Fin n) (ResidueField D)) • (1 : D) := by
        rw [hsmul, mul_one, ← hΦ, RingHom.comp_apply]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have h2 : d - ι (residue D d) ∈
        (maximalIdeal (MvPowerSeries (Fin n) (ResidueField D))) •
          (⊤ : Submodule (MvPowerSeries (Fin n) (ResidueField D)) D) := by
      rw [← hc]
      refine Submodule.sum_mem _ fun i _ => ?_
      have : c i • t i = (MvPowerSeries.X i : MvPowerSeries (Fin n) (ResidueField D)) • c i := by
        rw [hsmul, smul_eq_mul, hΦX, mul_comm]
      rw [this]
      refine Submodule.smul_mem_smul ?_ Submodule.mem_top
      refine (IsLocalRing.mem_maximalIdeal _).mpr fun hu => ?_
      have := MvPowerSeries.isUnit_constantCoeff _ hu
      simp at this
    have : d = ι (residue D d) + (d - ι (residue D d)) := by ring
    rw [this]
    exact Submodule.add_mem_sup h1 h2
  intro d
  have hd : d ∈ N := hN Submodule.mem_top
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hd
  exact ⟨a, by rw [← ha, hsmul, mul_one]⟩

private theorem completeCatenary_exists_coefficientField (D : Type u) [CommRing D] [IsLocalRing D]
    [IsNoetherianRing D] [IsAdicComplete (maximalIdeal D) D]
    (h : ringChar D = ringChar (ResidueField D)) :
    ∃ ι : ResidueField D →+* D, ∀ c, residue D (ι c) = c := by
  rcases CharP.char_is_prime_or_zero (ResidueField D) (ringChar (ResidueField D)) with hp | h0
  · have : Fact (ringChar (ResidueField D)).Prime := ⟨hp⟩
    have : CharP D (ringChar (ResidueField D)) := h ▸ ringChar.charP D
    exact LargeCharacteristic.exists_coefficientField (p := ringChar (ResidueField D))
  · have : CharP (ResidueField D) 0 := h0 ▸ ringChar.charP _
    have : CharZero (ResidueField D) := CharP.charP_to_charZero _
    exact LargeCharacteristic.CharZero.exists_coefficientField

theorem completeCatenary_exists_surjective_field (D : Type u) [CommRing D] [IsLocalRing D]
    [IsNoetherianRing D] [IsAdicComplete (maximalIdeal D) D]
    (h : ringChar D = ringChar (ResidueField D)) :
    ∃ (κ : Type u) (_ : Field κ) (n : ℕ) (ψ : MvPowerSeries (Fin n) κ →+* D),
      Function.Surjective ψ := by
  classical
  obtain ⟨ι, hι⟩ := completeCatenary_exists_coefficientField D h
  obtain ⟨s, hs⟩ := (maximalIdeal D).fg_of_isNoetherianRing
  let t : Fin s.card → D := fun i => (s.equivFin.symm i : D)
  have hrange : Set.range t = (s : Set D) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (s.equivFin.symm i).2
    · intro hx
      exact ⟨s.equivFin ⟨x, hx⟩, by simp [t]⟩
  have hspan : Ideal.span (Set.range t) = maximalIdeal D := by
    rw [hrange]; exact hs
  have htm : ∀ i, t i ∈ maximalIdeal D := fun i => hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨Φ, ⟨hΦ, hΦX, -⟩, -⟩ := LargeCharacteristic.substitution_existsUnique ι (maximalIdeal D) t htm
  exact ⟨ResidueField D, inferInstance, s.card, Φ,
    completeCatenary_surjective_of_generators ι hι t hspan Φ hΦ hΦX⟩

private theorem completeCatenary_hasHeightFormula_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (h : HasHeightFormula R) : HasHeightFormula S := by
  intro P hP
  have hQ : (P.comap e).IsPrime := Ideal.comap_isPrime _ _
  have h1 := h _ hQ
  rw [RingEquiv.height_comap] at h1
  have h2 : ringKrullDim (R ⧸ P.comap e) = ringKrullDim (S ⧸ P) :=
    ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ _ e
      (Ideal.map_comap_of_surjective _ e.surjective P).symm)
  rw [h2, ringKrullDim_eq_of_ringEquiv e] at h1
  exact h1

private theorem completeCatenary_ringChar_eq_of_field {κ L : Type*} [Field κ] [CommRing L]
    [IsLocalRing L] (f : κ →+* L) : ringChar L = ringChar (ResidueField L) := by
  have : CharP κ (ringChar κ) := ringChar.charP κ
  have h1 : CharP L (ringChar κ) := charP_of_injective_ringHom f.injective _
  have h2 : CharP (ResidueField L) (ringChar κ) :=
    charP_of_injective_ringHom ((residue L).comp f).injective _
  rw [ringChar.eq L (ringChar κ), ringChar.eq (ResidueField L) (ringChar κ)]

private theorem completeCatenary_isCatenaryRing_field (κ : Type u) [Field κ] (n m : ℕ) :
    IsCatenaryRing (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)) := by
  have hreg := completeCatenary_isRegularRing_mvPolynomial_field κ n m
  refine completeCatenary_isCatenaryRing_of_localization fun Q hQ => ?_
  apply completeCatenary_hasHeightFormula_of_completion
  have hchar := completeCatenary_ringChar_eq_of_field
    ((algebraMap (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)) (Localization.AtPrime Q)).comp
      ((MvPolynomial.C (σ := Fin m)).comp (MvPowerSeries.C (σ := Fin n) (R := κ))))
  obtain ⟨κ', _, n', ⟨e⟩⟩ := completeCatenary_completion_equiv_field (Localization.AtPrime Q) hchar
  exact completeCatenary_hasHeightFormula_of_ringEquiv e.symm
    (completeCatenary_hasHeightFormula_mvPowerSeries_field κ' n')

private theorem completeCatenary_isUnit_natCast_cohen {p q : ℕ} [Fact p.Prime] (hq : q.Prime)
    (hqp : q ≠ p) {C : Type*} [CommRing C] (hC : IsCohenRing p C) : IsUnit (q : C) := by
  by_contra hnu
  have hmem : (q : C) ∈ Ideal.span {(p : C)} :=
    (hC.mem_nonunits_iff _).mp (mem_nonunits_iff.mpr hnu)
  have hcop : IsCoprime (q : ℤ) (p : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hq Fact.out).mpr hqp)
  obtain ⟨a, b, hab⟩ := hcop.map (Int.castRingHom C)
  simp only [eq_intCast, Int.cast_natCast] at hab
  have h1 : (1 : C) ∈ Ideal.span {(p : C)} := hab ▸ Ideal.add_mem _
    (Ideal.mul_mem_left _ _ hmem) (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  exact (mem_nonunits_iff.mp ((hC.mem_nonunits_iff 1).mpr h1)) isUnit_one

private theorem completeCatenary_isCatenaryRing_cohen {p : ℕ} [Fact p.Prime] (C : Type u)
    [CommRing C] (hC : IsCohenRing p C) (n m : ℕ) :
    IsCatenaryRing (MvPolynomial (Fin m) (MvPowerSeries (Fin n) C)) := by
  have : IsRegularRing (MvPowerSeries (Fin n) C) := regularMixed_isRegularRing hC n
  have : IsRegularLocalRing (MvPowerSeries (Fin n) C) := regularMixed_isRegularLocalRing hC n
  have : IsDomain (MvPowerSeries (Fin n) C) := LargeCharacteristic.IsRegularLocalRing.isDomain _
  refine completeCatenary_isCatenaryRing_of_localization fun Q hQ => ?_
  apply completeCatenary_hasHeightFormula_of_completion
  have hcomap : (maximalIdeal (Localization.AtPrime Q)).under _ = Q :=
    IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime Q) Q
  by_cases hpQ : ((p : ℕ) : MvPolynomial (Fin m) (MvPowerSeries (Fin n) C)) ∈ Q
  · have hpm : ((p : ℕ) : Localization.AtPrime Q) ∈ maximalIdeal (Localization.AtPrime Q) := by
      rw [← hcomap] at hpQ
      rw [Ideal.under, Ideal.mem_comap, map_natCast] at hpQ
      exact hpQ
    have : CharP (ResidueField (Localization.AtPrime Q)) p :=
      (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
        rw [← map_natCast (residue (Localization.AtPrime Q)),
          (IsLocalRing.residue_eq_zero_iff _).mpr hpm])
    have hp0 := completeCatenary_natCast_ne_zero hC n m Q
    have hp := completeCatenary_localization_unramified hC n m Q hpQ
    obtain ⟨C', _, n', hC', ⟨e⟩⟩ := completeCatenary_completion_equiv_cohen
      (Localization.AtPrime Q) hp0 hp
    exact completeCatenary_hasHeightFormula_of_ringEquiv e.symm
      (completeCatenary_hasHeightFormula_mvPowerSeries_cohen hC' n')
  · have h0 : CharZero (ResidueField (Localization.AtPrime Q)) := by
      rcases CharP.char_is_prime_or_zero (ResidueField (Localization.AtPrime Q))
        (ringChar (ResidueField (Localization.AtPrime Q))) with hq | hq
      · exfalso
        have hqz : ((ringChar (ResidueField (Localization.AtPrime Q)) : ℕ) :
            ResidueField (Localization.AtPrime Q)) = 0 := ringChar.Nat.cast_ringChar
        have hqm : ((ringChar (ResidueField (Localization.AtPrime Q)) : ℕ) :
            Localization.AtPrime Q) ∈ maximalIdeal (Localization.AtPrime Q) :=
          (IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_natCast]; exact hqz)
        have hqQ : ((ringChar (ResidueField (Localization.AtPrime Q)) : ℕ) :
            MvPolynomial (Fin m) (MvPowerSeries (Fin n) C)) ∈ Q := by
          have h1 : ((ringChar (ResidueField (Localization.AtPrime Q)) : ℕ) :
              MvPolynomial (Fin m) (MvPowerSeries (Fin n) C)) ∈
              (maximalIdeal (Localization.AtPrime Q)).under _ := by
            rw [Ideal.under, Ideal.mem_comap, map_natCast]
            exact hqm
          rwa [hcomap] at h1
        by_cases hqp : ringChar (ResidueField (Localization.AtPrime Q)) = p
        · rw [hqp] at hqQ
          exact hpQ hqQ
        · have hu := completeCatenary_isUnit_natCast_cohen hq hqp hC
          have hu' := hu.map ((MvPolynomial.C (σ := Fin m)).comp (MvPowerSeries.C (σ := Fin n) (R := C)))
          rw [map_natCast] at hu'
          exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ hqQ hu')
      · have : CharP (ResidueField (Localization.AtPrime Q)) 0 := hq ▸ ringChar.charP _
        exact CharP.charP_to_charZero _
    have : CharZero (Localization.AtPrime Q) := (residue (Localization.AtPrime Q)).charZero
    have hchar : ringChar (Localization.AtPrime Q) =
        ringChar (ResidueField (Localization.AtPrime Q)) := by
      rw [ringChar.eq_zero, ringChar.eq_zero]
    obtain ⟨κ', _, n', ⟨e⟩⟩ := completeCatenary_completion_equiv_field (Localization.AtPrime Q) hchar
    exact completeCatenary_hasHeightFormula_of_ringEquiv e.symm
      (completeCatenary_hasHeightFormula_mvPowerSeries_field κ' n')

theorem completeCatenary_isUniversallyCatenaryRing (D : Type u) [CommRing D] [IsLocalRing D]
    [IsNoetherianRing D] [IsAdicComplete (maximalIdeal D) D] : IsUniversallyCatenaryRing D := by
  intro B _ _ hB
  obtain ⟨m, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hB
  by_cases hchar : ringChar D = ringChar (ResidueField D)
  · obtain ⟨κ, _, n, ψ, hψ⟩ := completeCatenary_exists_surjective_field D hchar
    exact completeCatenary_isCatenaryRing_of_surjective
      ((f : MvPolynomial (Fin m) D →+* B).comp (MvPolynomial.map ψ))
      (hf.comp (MvPolynomial.map_surjective ψ hψ)) (completeCatenary_isCatenaryRing_field κ n m)
  · rcases CharP.char_is_prime_or_zero (ResidueField D) (ringChar (ResidueField D)) with hp | h0
    · have : Fact (ringChar (ResidueField D)).Prime := ⟨hp⟩
      have : CharP (ResidueField D) (ringChar (ResidueField D)) := ringChar.charP _
      obtain ⟨C, _, n, ψ, hC, hψ, -⟩ :=
        LargeCharacteristic.Mixed.cohenStructure_exists_surjective (ringChar (ResidueField D)) D
      exact completeCatenary_isCatenaryRing_of_surjective
        ((f : MvPolynomial (Fin m) D →+* B).comp (MvPolynomial.map ψ))
        (hf.comp (MvPolynomial.map_surjective ψ hψ)) (completeCatenary_isCatenaryRing_cohen C hC n m)
    · exfalso
      apply hchar
      have : CharP (ResidueField D) 0 := h0 ▸ ringChar.charP _
      have : CharZero (ResidueField D) := CharP.charP_to_charZero _
      have : CharZero D := (residue D).charZero
      rw [ringChar.eq_zero, ringChar.eq_zero]

end LargeCharacteristic.Mixed

end
