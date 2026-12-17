import LargeCharacteristic.Mixed.GenericFibre

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Topology IsLocalRing

namespace LargeCharacteristic.Mixed

variable {X : Scheme.{u}}

def goodSetBad (V : X.Opens) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨(V : Set X)ᶜ, V.isOpen.isClosed_compl⟩

theorem goodSetBad_support (V : X.Opens) : ((goodSetBad V).support : Set X) = (V : Set X)ᶜ := by
  simp [goodSetBad]

section Algebra

private lemma goodSet_indep_comp {A : Type*} [CommRing A] [IsLocalRing A] {ι κ : Type*}
    [Fintype ι] [Fintype κ] (x : ι → A)
    (hind : ∀ a : ι → A, ∑ i, a i * x i ∈ maximalIdeal A ^ 2 → ∀ i, a i ∈ maximalIdeal A)
    (f : κ → ι) (hf : Function.Injective f) :
    ∀ a : κ → A, ∑ k, a k * x (f k) ∈ maximalIdeal A ^ 2 → ∀ k, a k ∈ maximalIdeal A := by
  classical
  intro a ha k
  set b : ι → A := Function.extend f a 0 with hb
  have hsum : ∑ i, b i * x i = ∑ k, a k * x (f k) := by
    have h1 : ∑ k, a k * x (f k) = ∑ i ∈ Finset.univ.map ⟨f, hf⟩, b i * x i := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [hb, hf.extend_apply]
    rw [h1]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have : ¬ ∃ k, f k = i := by
      rintro ⟨k, rfl⟩
      exact hi (Finset.mem_map_of_mem _ (Finset.mem_univ k))
    simp [hb, Function.extend_apply' _ _ _ this]
  have := hind b (hsum ▸ ha) (f k)
  simpa [hb, hf.extend_apply] using this

private lemma goodSet_height_add_dim_le {A : Type*} [CommRing A] (Q : Ideal A) [Q.IsPrime] :
    (Q.height : WithBot ℕ∞) + ringKrullDim (A ⧸ Q) ≤ ringKrullDim A := by
  let P : PrimeSpectrum A := ⟨Q, inferInstance⟩
  have hZ : PrimeSpectrum.zeroLocus (R := A) (Q : Set A) = Set.Ici P := by
    ext q
    simp [PrimeSpectrum.mem_zeroLocus, Set.mem_Ici, P, ← PrimeSpectrum.asIdeal_le_asIdeal]
  rw [ringKrullDim_quotient, hZ, ← Order.coheight_eq_krullDim_Ici,
    show Q.height = Order.height P from PrimeSpectrum.height_eq_orderHeight P]
  have : Nonempty (PrimeSpectrum A) := ⟨P⟩
  rw [ringKrullDim, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
  exact_mod_cast le_iSup (fun a : PrimeSpectrum A => Order.height a + Order.coheight a) P

private lemma goodSet_le_height {A : Type u} [CommRing A] [IsRegularLocalRing A] {n : ℕ}
    (x : Fin n → A) (hx : ∀ i, x i ∈ maximalIdeal A)
    (hind : ∀ a : Fin n → A, ∑ i, a i * x i ∈ maximalIdeal A ^ 2 → ∀ i, a i ∈ maximalIdeal A) :
    (n : ℕ∞) ≤ (Ideal.span (Set.range x)).height := by
  classical
  let Q : ∀ k : ℕ, k ≤ n → Ideal A := fun k hk => Ideal.span (Set.range (x ∘ Fin.castLE hk))
  have hreg : ∀ k (hk : k ≤ n), IsRegularLocalRing (A ⧸ Q k hk) ∧
      ringKrullDim (A ⧸ Q k hk) + (k : WithBot ℕ∞) = ringKrullDim A := by
    intro k hk
    have := regularQuotient_of_independent (x ∘ Fin.castLE hk) (fun i => hx _)
      (goodSet_indep_comp x hind _ (Fin.castLE_injective hk))
    simpa using this
  have hprime : ∀ k (hk : k ≤ n), (Q k hk).IsPrime := by
    intro k hk
    have := (hreg k hk).1
    have := IsRegularLocalRing.isDomain (A ⧸ Q k hk)
    exact (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  have hcount : ∀ k (hk : k ≤ n), ∃ e : ℕ, ringKrullDim (A ⧸ Q k hk) = (e : WithBot ℕ∞) ∧
      e + k = (maximalIdeal A).spanFinrank := by
    intro k hk
    have := (hreg k hk).1
    refine ⟨(maximalIdeal (A ⧸ Q k hk)).spanFinrank,
      (IsRegularLocalRing.spanFinrank_maximalIdeal).symm, ?_⟩
    have h := (hreg k hk).2
    rw [← (IsRegularLocalRing.spanFinrank_maximalIdeal (R := A ⧸ Q k hk)),
      ← (IsRegularLocalRing.spanFinrank_maximalIdeal (R := A))] at h
    exact_mod_cast h
  have hmono : ∀ k (hk : k + 1 ≤ n), Q k (Nat.le_of_succ_le hk) < Q (k + 1) hk := by
    intro k hk
    refine lt_of_le_of_ne ?_ fun h => ?_
    · refine Ideal.span_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨Fin.castSucc i, rfl⟩
    · obtain ⟨e1, he1, h1⟩ := hcount k (Nat.le_of_succ_le hk)
      obtain ⟨e2, he2, h2⟩ := hcount (k + 1) hk
      have h3 : ringKrullDim (A ⧸ Q k (Nat.le_of_succ_le hk)) =
          ringKrullDim (A ⧸ Q (k + 1) hk) := by rw [h]
      rw [he1, he2] at h3
      have h4 : e1 = e2 := by exact_mod_cast h3
      omega
  let s : LTSeries (PrimeSpectrum A) :=
    { length := n
      toFun := fun k => ⟨Q k.val (Nat.lt_succ_iff.mp k.isLt), hprime _ _⟩
      step := fun i => hmono i.val i.isLt }
  have hlast : (s.last).asIdeal = Ideal.span (Set.range x) := by
    show Ideal.span (Set.range (x ∘ Fin.castLE _)) = _
    have hxx : (x ∘ Fin.castLE (Nat.lt_succ_iff.mp (Fin.last n).isLt)) = x := by
      funext i
      exact congrArg x (Fin.ext rfl)
    rw [hxx]
  have h := Order.length_le_height_last (p := s)
  rw [← PrimeSpectrum.height_eq_orderHeight, hlast] at h
  exact h

private lemma goodSet_indep_of_quotient {A : Type u} [CommRing A] [IsRegularLocalRing A]
    {ι : Type*} [Fintype ι] (x : ι → A) (hx : ∀ i, x i ∈ maximalIdeal A)
    (hreg : IsRegularLocalRing (A ⧸ Ideal.span (Set.range x)))
    (hht : (Fintype.card ι : ℕ∞) ≤ (Ideal.span (Set.range x)).height) :
    ∀ a : ι → A, ∑ i, a i * x i ∈ maximalIdeal A ^ 2 → ∀ i, a i ∈ maximalIdeal A := by
  classical
  set Q := Ideal.span (Set.range x) with hQ
  have hQp : Q.IsPrime := by
    have := IsRegularLocalRing.isDomain (A ⧸ Q)
    exact (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  have hQm : Q ≤ maximalIdeal A := Ideal.span_le.mpr (Set.range_subset_iff.mpr hx)
  set d := (maximalIdeal A).spanFinrank with hd
  set e := (maximalIdeal (A ⧸ Q)).spanFinrank with he
  have hcard : Fintype.card ι + e ≤ d := by
    have hD := goodSet_height_add_dim_le Q
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := A ⧸ Q),
      ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)] at hD
    have h0 : (((Fintype.card ι : ℕ∞)) : WithBot ℕ∞) ≤ (Q.height : WithBot ℕ∞) :=
      WithBot.coe_le_coe.mpr hht
    have h1 : (((Fintype.card ι : ℕ∞)) : WithBot ℕ∞) + (e : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) :=
      le_trans (add_le_add_left h0 _) hD
    exact_mod_cast h1
  obtain ⟨G, hGcard, hGspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsNoetherian.noetherian (maximalIdeal (A ⧸ Q)))
  let lift : A ⧸ Q → A := Function.surjInv Ideal.Quotient.mk_surjective
  have hlift : ∀ b, Ideal.Quotient.mk Q (lift b) = b :=
    Function.surjInv_eq Ideal.Quotient.mk_surjective
  set G' : Finset A := G.image lift with hG'
  have hG'm : ∀ g ∈ G', g ∈ maximalIdeal A := by
    intro g hg
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hg
    have hbm : b ∈ maximalIdeal (A ⧸ Q) := hGspan ▸ Submodule.subset_span hb
    by_contra hn
    have hu : IsUnit (lift b) := (IsLocalRing.mem_maximalIdeal _).not.mp hn |> not_not.mp
    exact (IsLocalRing.mem_maximalIdeal _).mp hbm (by simpa [hlift] using hu.map (Ideal.Quotient.mk Q))
  have hmspan : maximalIdeal A ≤ Ideal.span ((G' : Set A) ∪ Set.range x) := by
    intro a ha
    have h1 : Ideal.Quotient.mk Q a ∈ maximalIdeal (A ⧸ Q) := by
      rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk Q) Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem _ ha
    have h2 : maximalIdeal (A ⧸ Q) = (Ideal.span (G' : Set A)).map (Ideal.Quotient.mk Q) := by
      rw [Ideal.map_span, hG', Finset.coe_image, ← Set.image_comp]
      have : (Ideal.Quotient.mk Q ∘ lift) = id := funext hlift
      rw [this, Set.image_id]
      exact hGspan.symm
    rw [h2] at h1
    have h3 := Ideal.mem_comap.mpr h1
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker] at h3
    rw [Ideal.span_union]
    exact h3
  let c : A → CotangentSpace A := fun a =>
    if h : a ∈ maximalIdeal A then (maximalIdeal A).toCotangent ⟨a, h⟩ else 0
  have hc : ∀ a (h : a ∈ maximalIdeal A), c a = (maximalIdeal A).toCotangent ⟨a, h⟩ :=
    fun a h => dif_pos h
  let v : ι → CotangentSpace A := fun i => (maximalIdeal A).toCotangent ⟨x i, hx i⟩
  set W : Submodule (ResidueField A) (CotangentSpace A) :=
    Submodule.span (ResidueField A) (c '' ((G' : Set A) ∪ Set.range x)) with hW
  have hWtop : W = ⊤ := by
    rw [eq_top_iff]
    rintro w -
    obtain ⟨⟨y, hy⟩, rfl⟩ := (maximalIdeal A).toCotangent_surjective w
    rw [← hc y hy]
    have hy' := hmspan hy
    have hsub : Ideal.span ((G' : Set A) ∪ Set.range x) ≤ maximalIdeal A := by
      rw [Ideal.span_le]
      rintro z (hz | ⟨i, rfl⟩)
      · exact hG'm z hz
      · exact hx i
    induction hy' using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span ⟨z, hz, rfl⟩
    | zero =>
      rw [hc 0 (zero_mem _)]
      have : (⟨0, zero_mem _⟩ : maximalIdeal A) = 0 := rfl
      rw [this, map_zero]
      exact zero_mem _
    | add a b ha hb iha ihb =>
      have ha' := hsub ha
      have hb' := hsub hb
      rw [hc _ (add_mem ha' hb')]
      have : (⟨a + b, add_mem ha' hb'⟩ : maximalIdeal A) = ⟨a, ha'⟩ + ⟨b, hb'⟩ := rfl
      rw [this, map_add, ← hc a ha', ← hc b hb']
      exact add_mem (iha ha') (ihb hb')
    | smul r a ha iha =>
      have ha' := hsub ha
      have hra : r • a ∈ maximalIdeal A := Ideal.mul_mem_left _ _ ha'
      rw [hc _ hra]
      have : (⟨r • a, hra⟩ : maximalIdeal A) = r • ⟨a, ha'⟩ := rfl
      rw [this, map_smul, ← hc a ha', ← algebraMap_smul (ResidueField A)]
      exact W.smul_mem _ (iha ha')
  have hcv : c '' Set.range x = Set.range v := by
    ext w
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (hc _ (hx i)).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨x i, ⟨i, rfl⟩, hc _ (hx i)⟩
  have hfin : d ≤ e + Module.finrank (ResidueField A) (Submodule.span (ResidueField A) (Set.range v)) := by
    have h1 : d = Module.finrank (ResidueField A) (CotangentSpace A) :=
      spanFinrank_maximalIdeal_eq_finrank_cotangentSpace A
    have h2 : Module.finrank (ResidueField A) (CotangentSpace A) =
        Module.finrank (ResidueField A) W := by
      rw [hWtop, finrank_top]
    rw [h1, h2, hW, Set.image_union, Submodule.span_union, hcv]
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_right ?_ _)
    have hcG : c '' (G' : Set A) = ((G'.image c : Finset _) : Set _) := by simp
    rw [hcG]
    refine (finrank_span_finset_le_card _).trans ?_
    refine Finset.card_image_le.trans ?_
    rw [hG']
    exact Finset.card_image_le.trans hGcard.le
  have hli : LinearIndependent (ResidueField A) v := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    have := finrank_range_le_card (R := ResidueField A) v
    exact le_antisymm (by unfold Set.finrank; omega) this
  intro a ha i
  have hmem : ∑ j, a j * x j ∈ maximalIdeal A :=
    Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hx j)
  have h0 : (maximalIdeal A).toCotangent ⟨∑ j, a j * x j, hmem⟩ = 0 :=
    (Ideal.toCotangent_eq_zero _ _).mpr ha
  have hsum : (⟨∑ j, a j * x j, hmem⟩ : maximalIdeal A) = ∑ j, a j • (⟨x j, hx j⟩ : maximalIdeal A) := by
    ext1
    simp [smul_eq_mul]
  rw [hsum, map_sum] at h0
  have h0' : ∑ j, IsLocalRing.residue A (a j) • v j = 0 := by
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← IsLocalRing.ResidueField.algebraMap_eq, algebraMap_smul]
  have := (Fintype.linearIndependent_iff.mp hli) _ h0' i
  exact (IsLocalRing.residue_eq_zero_iff _).mp this

private lemma goodSet_exists_mul_le {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime]
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization.AtPrime S p] {I J : Ideal R}
    (hI : I.FG) (h : I.map (algebraMap R S) ≤ J.map (algebraMap R S)) :
    ∃ g ∉ p, ∀ a ∈ I, g * a ∈ J := by
  classical
  obtain ⟨s, rfl⟩ := hI
  have key : ∀ a ∈ s, ∃ t ∉ p, t * a ∈ J := by
    intro a ha
    have h1 := h (Ideal.mem_map_of_mem _ (Ideal.subset_span ha))
    obtain ⟨⟨j, t⟩, hjt⟩ := (IsLocalization.mem_map_algebraMap_iff p.primeCompl S).mp h1
    have h2 : algebraMap R S (a * t) = algebraMap R S j := by simpa [map_mul] using hjt
    obtain ⟨⟨u, hu⟩, hu'⟩ := (IsLocalization.eq_iff_exists p.primeCompl S).mp h2
    refine ⟨u * t, fun hm => ?_, ?_⟩
    · rcases ‹p.IsPrime›.mem_or_mem hm with h3 | h3
      · exact hu h3
      · exact t.2 h3
    · have : u * t * a = u * j := by rw [← hu']; ring
      rw [this]
      exact J.mul_mem_left _ j.2
  choose t ht ht' using key
  refine ⟨∏ a ∈ s.attach, t a.1 a.2, fun hm => ?_, fun b hb => ?_⟩
  · obtain ⟨a, -, ha⟩ := (‹p.IsPrime›.prod_mem_iff).mp hm
    exact ht a.1 a.2 ha
  · induction hb using Submodule.span_induction with
    | mem a ha =>
      rw [mul_comm, ← Finset.mul_prod_erase _ _ (Finset.mem_attach s ⟨a, ha⟩),
        show ∀ u v : R, a * (u * v) = v * (u * a) from fun u v => by ring]
      exact J.mul_mem_left _ (ht' a ha)
    | zero => simp
    | add a b _ _ iha ihb => rw [mul_add]; exact J.add_mem iha ihb
    | smul r a _ iha =>
      rw [smul_eq_mul, mul_left_comm]
      exact J.mul_mem_left _ iha

private lemma goodSet_regular_quotient_iff {R : Type*} [CommRing R] (I q : Ideal R) [q.IsPrime]
    (hIq : I ≤ q) (S : Type*) [CommRing S] [Algebra R S] [IsLocalization.AtPrime S q] :
    haveI := Ideal.isPrime_map_quotientMk_of_isPrime hIq
    (IsRegularLocalRing (Localization.AtPrime (q.map (Ideal.Quotient.mk I))) ↔
      IsRegularLocalRing (S ⧸ I.map (algebraMap R S))) := by
  have := Ideal.isPrime_map_quotientMk_of_isPrime hIq
  set L := Localization.AtPrime (q.map (Ideal.Quotient.mk I))
  have hT : q.primeCompl.map (Ideal.Quotient.mk I) = (q.map (Ideal.Quotient.mk I)).primeCompl := by
    ext b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    constructor
    · rintro ⟨a', ha', he⟩
      intro hm
      rw [← he] at hm
      exact ha' ((Ideal.mem_quotient_iff_mem hIq).mp hm)
    · intro hb
      refine ⟨a, fun ha => hb ?_, rfl⟩
      exact (Ideal.mem_quotient_iff_mem hIq).mpr ha
  have : IsLocalization (q.primeCompl.map (Ideal.Quotient.mk I)) L := by
    rw [hT]; infer_instance
  let φ : S →+* L := IsLocalization.map L (Ideal.Quotient.mk I)
    (hT.symm ▸ q.primeCompl.le_comap_map)
  have hsurj : Function.Surjective φ :=
    IsLocalization.map_surjective_of_surjective q.primeCompl S L Ideal.Quotient.mk_surjective
  have hker : RingHom.ker φ = I.map (algebraMap R S) := by
    rw [IsLocalization.ker_map L (Ideal.Quotient.mk I) hT, Ideal.mk_ker]
  let e : S ⧸ I.map (algebraMap R S) ≃+* L :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  exact ⟨fun h => IsRegularLocalRing.of_ringEquiv e.symm,
    fun h => IsRegularLocalRing.of_ringEquiv e⟩

private lemma goodSet_exists_indep_nhd {R : Type u} [CommRing R] [IsNoetherianRing R]
    (hJ : IsJTwoRing R) (p : Ideal R) [p.IsPrime] (Sp : Type u) [CommRing Sp] [Algebra R Sp]
    [IsLocalization.AtPrime Sp p] [IsRegularLocalRing Sp]
    {ι : Type*} [Fintype ι] (h : ι → R) (hh : ∀ i, h i ∈ p)
    (hind : ∀ a : ι → Sp, ∑ i, a i * algebraMap R Sp (h i) ∈ maximalIdeal Sp ^ 2 →
      ∀ i, a i ∈ maximalIdeal Sp) :
    ∃ g ∉ p, ∀ (q : Ideal R) [q.IsPrime], g ∉ q → (∀ i, h i ∈ q) →
      ∀ (Sq : Type u) [CommRing Sq] [Algebra R Sq] [IsLocalization.AtPrime Sq q]
        [IsRegularLocalRing Sq],
      ∀ a : ι → Sq, ∑ i, a i * algebraMap R Sq (h i) ∈ maximalIdeal Sq ^ 2 →
        ∀ i, a i ∈ maximalIdeal Sq := by
  classical
  set I : Ideal R := Ideal.span (Set.range h) with hIdef
  have hmapI : ∀ (T : Type u) [CommRing T] [Algebra R T],
      I.map (algebraMap R T) = Ideal.span (Set.range fun i => algebraMap R T (h i)) := by
    intro T _ _
    rw [hIdef, Ideal.map_span, ← Set.range_comp]
    rfl
  set x : ι → Sp := fun i => algebraMap R Sp (h i) with hxdef
  have hx : ∀ i, x i ∈ maximalIdeal Sp := fun i =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff Sp p (h i)).mpr (hh i)

  have hquot := regularQuotient_of_independent x hx hind
  set IA := Ideal.span (Set.range x) with hIA
  have hIAeq : I.map (algebraMap R Sp) = IA := hmapI Sp
  have hIAp : IA.IsPrime := by
    have := hquot.1
    have := IsRegularLocalRing.isDomain (Sp ⧸ IA)
    exact (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  have hhtIA : (Fintype.card ι : ℕ∞) ≤ IA.height := by
    let eqv := Fintype.equivFin ι
    have h1 := goodSet_le_height (x ∘ eqv.symm) (fun i => hx _)
      (goodSet_indep_comp x hind _ eqv.symm.injective)
    have h2 : Set.range (x ∘ eqv.symm) = Set.range x := eqv.symm.surjective.range_comp x
    rw [h2] at h1
    exact h1
  set P : Ideal R := IA.comap (algebraMap R Sp) with hPdef
  have hPp : P.IsPrime := Ideal.comap_isPrime _ _
  have hhtP : (Fintype.card ι : ℕ∞) ≤ P.height := by
    rw [hPdef, show IA.comap (algebraMap R Sp) = IA.under R from rfl,
      IsLocalization.height_under p.primeCompl IA]
    exact hhtIA
  have hPmap : P.map (algebraMap R Sp) = IA := IsLocalization.map_under p.primeCompl Sp IA
  have hIP : I ≤ P := by
    rw [hPdef, ← hIAeq]
    exact Ideal.le_comap_map
  have hPle : P ≤ p := by
    rw [hPdef, ← IsLocalization.AtPrime.under_maximalIdeal Sp p]
    exact Ideal.comap_mono (Ideal.span_le.mpr (Set.range_subset_iff.mpr hx))
  obtain ⟨g1, hg1p, hg1⟩ := goodSet_exists_mul_le p Sp (IsNoetherian.noetherian P)
    (I := P) (J := I) (by rw [hPmap, hIAeq])

  have hIp : I ≤ p := hIP.trans hPle
  have hopen := hJ (R ⧸ I)
  have := Ideal.isPrime_map_quotientMk_of_isPrime hIp
  let z0 : PrimeSpectrum (R ⧸ I) := ⟨p.map (Ideal.Quotient.mk I), inferInstance⟩
  have hz0 : z0 ∈ {z : PrimeSpectrum (R ⧸ I) |
      IsRegularLocalRing (Localization.AtPrime z.asIdeal)} := by
    show IsRegularLocalRing (Localization.AtPrime (p.map (Ideal.Quotient.mk I)))
    rw [goodSet_regular_quotient_iff I p hIp Sp, hIAeq]
    exact hquot.1
  obtain ⟨_, ⟨gb, rfl⟩, hz0b, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hz0 hopen
  obtain ⟨g2, rfl⟩ := Ideal.Quotient.mk_surjective gb
  have hg2p : g2 ∉ p := by
    intro hm
    exact hz0b (Ideal.mem_map_of_mem _ hm)
  refine ⟨g1 * g2, fun hm => ?_, ?_⟩
  · rcases ‹p.IsPrime›.mem_or_mem hm with h3 | h3
    · exact hg1p h3
    · exact hg2p h3
  intro q _ hgq hhq Sq _ _ _ _
  have hg1q : g1 ∉ q := fun hm => hgq (q.mul_mem_right _ hm)
  have hg2q : g2 ∉ q := fun hm => hgq (q.mul_mem_left _ hm)
  have hIq : I ≤ q := Ideal.span_le.mpr (Set.range_subset_iff.mpr hhq)
  have hPq : P ≤ q := by
    intro a ha
    rcases ‹q.IsPrime›.mem_or_mem (hIq (hg1 a ha)) with h3 | h3
    · exact absurd h3 hg1q
    · exact h3

  have := Ideal.isPrime_map_quotientMk_of_isPrime hIq
  have hzq : (⟨q.map (Ideal.Quotient.mk I), inferInstance⟩ : PrimeSpectrum (R ⧸ I)) ∈
      PrimeSpectrum.basicOpen (Ideal.Quotient.mk I g2) := by
    intro hm
    exact hg2q ((Ideal.mem_quotient_iff_mem hIq).mp hm)
  have hregq : IsRegularLocalRing (Sq ⧸ I.map (algebraMap R Sq)) :=
    (goodSet_regular_quotient_iff I q hIq Sq).mp (hsub hzq)

  have hPI : P.map (algebraMap R Sq) = I.map (algebraMap R Sq) := by
    refine le_antisymm ?_ (Ideal.map_mono hIP)
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    have hu : IsUnit (algebraMap R Sq g1) :=
      IsLocalization.map_units Sq (⟨g1, hg1q⟩ : q.primeCompl)
    obtain ⟨u, hu'⟩ := hu
    have : algebraMap R Sq a = ↑u⁻¹ * algebraMap R Sq (g1 * a) := by
      rw [map_mul, ← hu', ← mul_assoc, Units.inv_mul, one_mul]
    rw [Ideal.mem_comap, this]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hg1 a ha))
  have hhtq : (Fintype.card ι : ℕ∞) ≤ (I.map (algebraMap R Sq)).height := by
    rw [← hPI, IsLocalization.height_map_of_disjoint q.primeCompl P
      ((Set.disjoint_left).mpr fun a ha hb => ha (hPq hb))]
    exact hhtP
  rw [hmapI Sq] at hregq hhtq
  exact goodSet_indep_of_quotient (fun i => algebraMap R Sq (h i))
    (fun i => (IsLocalization.AtPrime.to_map_mem_maximal_iff Sq q (h i)).mpr (hhq i)) hregq hhtq

end Algebra

section Geometry

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace

variable {X : Scheme.{u}}

private lemma goodSet_noetherianSpace {d : ℕ} (hX : ExcellentHypotheses d X) :
    NoetherianSpace X := by
  have : IsLocallyNoetherian X :=
    ⟨fun U => Excellent.isNoetherianRing_affineOpen_of_excellent hX.2.2.1 U⟩
  have : CompactSpace X := hX.1
  have : IsNoetherian X := {}
  infer_instance

private lemma goodSet_exists_specializes {α : Type*} [TopologicalSpace α] [NoetherianSpace α]
    [QuasiSober α] {W C : Set α} (hW : IsOpen W) (hC : IsClosed C) {x : α}
    (hx : x ∈ closure (W ∩ C)) : ∃ y ∈ W ∩ C, y ⤳ x := by
  obtain ⟨S, hSf, hScl, hSirr, hCS⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hC
  set S' := {Z ∈ S | (W ∩ Z).Nonempty} with hS'
  have hsub : W ∩ C ⊆ ⋃₀ S' := by
    rintro y ⟨hyW, hyC⟩
    rw [hCS] at hyC
    obtain ⟨Z, hZ, hyZ⟩ := hyC
    exact ⟨Z, ⟨hZ, y, hyW, hyZ⟩, hyZ⟩
  have hcl : IsClosed (⋃₀ S') := by
    rw [Set.sUnion_eq_biUnion]
    exact (hSf.subset (Set.sep_subset _ _)).isClosed_biUnion fun Z hZ => hScl Z hZ.1
  obtain ⟨Z, ⟨hZS, y0, hy0W, hy0Z⟩, hxZ⟩ := closure_minimal hsub hcl hx
  obtain ⟨η, hη⟩ := QuasiSober.sober (hSirr Z hZS) (hScl Z hZS)
  refine ⟨η, ⟨(hη.specializes hy0Z).mem_open hW hy0W, ?_⟩, hη.specializes hxZ⟩
  rw [hCS]
  exact ⟨Z, hZS, hη.mem⟩

private lemma goodSet_map_germ_eq (I : X.IdealSheafData) {x : X} (U V : X.affineOpens)
    (hxU : x ∈ U.1) (hxV : x ∈ V.1) :
    Ideal.map (X.presheaf.germ U.1 x hxU).hom (I.ideal U) =
      Ideal.map (X.presheaf.germ V.1 x hxV).hom (I.ideal V) := by
  have key : ∀ (W U : X.affineOpens) (hWU : W ≤ U) (hxW : x ∈ W.1),
      Ideal.map (X.presheaf.germ U.1 x (hWU hxW)).hom (I.ideal U) =
        Ideal.map (X.presheaf.germ W.1 x hxW).hom (I.ideal W) := by
    intro W U hWU hxW
    rw [← I.map_ideal hWU]
    simp only [Ideal.map_map, ← CommRingCat.hom_comp]
    congr 2
    exact (TopCat.Presheaf.germ_res X.presheaf (homOfLE (show W.1 ≤ U.1 from hWU)) x hxW).symm
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWUV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_inter hxU hxV) (U.1.isOpen.inter V.1.isOpen)
  rw [key ⟨W, hW⟩ U (fun y hy => (hWUV hy).1) hxW, key ⟨W, hW⟩ V (fun y hy => (hWUV hy).2) hxW]

private lemma goodSet_fromSpec_mem_support (I : X.IdealSheafData) {V : X.Opens}
    (hV : IsAffineOpen V) (y : PrimeSpectrum Γ(X, V)) :
    hV.fromSpec y ∈ I.support ↔ I.ideal ⟨V, hV⟩ ≤ y.asIdeal := by
  have hy : hV.fromSpec y ∈ (V : Set X) := by
    rw [← hV.range_fromSpec]
    exact Set.mem_range_self y
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨V, hV⟩) hy]
  have h2 : hV.fromSpec y ∈ X.zeroLocus (U := V) (I.ideal ⟨V, hV⟩ : Set Γ(X, V)) ↔
      y ∈ PrimeSpectrum.zeroLocus (I.ideal ⟨V, hV⟩ : Set Γ(X, V)) := by
    rw [← hV.fromSpec_preimage_zeroLocus]
    rfl
  rw [h2, PrimeSpectrum.mem_zeroLocus]
  exact SetLike.coe_subset_coe

private lemma goodSet_fromSpec_mem_basicOpen {V : X.Opens} (hV : IsAffineOpen V)
    (y : PrimeSpectrum Γ(X, V)) (g : Γ(X, V)) : hV.fromSpec y ∈ X.basicOpen g ↔ g ∉ y.asIdeal := by
  have h := hV.fromSpec_preimage_basicOpen g
  constructor
  · intro hm
    have : y ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen g := hm
    rw [h] at this
    exact this
  · intro hm
    have : y ∈ PrimeSpectrum.basicOpen g := hm
    rw [← h] at this
    exact this

end Geometry

section Main

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace

variable {X : Scheme.{u}}

private lemma goodSet_map_le_of_mul {R : Type*} [CommRing R] (q : Ideal R) [q.IsPrime]
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization.AtPrime S q] {I J : Ideal R} {g : R}
    (hg : g ∉ q) (hIJ : ∀ a ∈ I, g * a ∈ J) :
    I.map (algebraMap R S) ≤ J.map (algebraMap R S) := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  have hu : IsUnit (algebraMap R S g) := IsLocalization.map_units S (⟨g, hg⟩ : q.primeCompl)
  obtain ⟨u, hu'⟩ := hu
  have : algebraMap R S a = ↑u⁻¹ * algebraMap R S (g * a) := by
    rw [map_mul, ← hu', ← mul_assoc, Units.inv_mul, one_mul]
  rw [Ideal.mem_comap, this]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hIJ a ha))

theorem goodSet_isOpen {d : ℕ} (hX : ExcellentHypotheses d X) (U₀ : X.Opens) {m : ℕ}
    (H : Fin m → X.IdealSheafData) : IsOpen {x : X | boundaryGoodAt U₀ H x} := by
  classical
  have hN : NoetherianSpace X := goodSet_noetherianSpace hX
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hV : IsAffineOpen V := hV
  obtain ⟨y0, rfl⟩ : ∃ y0, hV.fromSpec y0 = x := ⟨_, hV.fromSpec_primeIdealOf ⟨x, hxV⟩⟩
  have := y0.isPrime
  have hRex : IsExcellentRing Γ(X, V) := Excellent.isExcellentRing_affineOpen hX.2.2.1 ⟨V, hV⟩
  have hRn : IsNoetherianRing Γ(X, V) := hRex.1
  have hmemV : ∀ y : PrimeSpectrum Γ(X, V), hV.fromSpec y ∈ V := by
    intro y
    rw [← SetLike.mem_coe, ← hV.range_fromSpec]
    exact Set.mem_range_self y
  obtain ⟨hreg, ⟨zx, hzgen, hzind⟩, hgen⟩ := hx
  let _ : Algebra Γ(X, V) (X.presheaf.stalk (hV.fromSpec y0)) :=
    (X.presheaf.germ V (hV.fromSpec y0) (hmemV y0)).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk (hV.fromSpec y0)) y0.asIdeal :=
    hV.isLocalization_stalk' y0 (hmemV y0)
  have : IsRegularLocalRing (X.presheaf.stalk (hV.fromSpec y0)) := hreg
  set S := Finset.univ.filter (fun j => hV.fromSpec y0 ∈ (H j).support) with hS
  have hmk : ∀ j, ∃ (a : Γ(X, V)) (s : y0.asIdeal.primeCompl),
      IsLocalization.mk' (X.presheaf.stalk (hV.fromSpec y0)) a s = zx j :=
    fun j => by
      obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.mk'_surjective y0.asIdeal.primeCompl (zx j)
      exact ⟨a, s, h⟩
  choose a s hs using hmk

  have hgenx : ∀ j ∈ S, ((H j).ideal ⟨V, hV⟩).map (algebraMap Γ(X, V) _) =
      (Ideal.span {a j}).map (algebraMap Γ(X, V) (X.presheaf.stalk (hV.fromSpec y0))) := by
    intro j hj
    have h1 := hzgen j (Finset.mem_filter.mp hj).2 ⟨V, hV⟩ (hmemV y0)
    change ((H j).ideal ⟨V, hV⟩).map (algebraMap Γ(X, V) _) = _ at h1
    rw [h1, Ideal.map_span, Set.image_singleton, ← hs j]
    have hu : IsUnit (algebraMap Γ(X, V) (X.presheaf.stalk (hV.fromSpec y0)) (s j : Γ(X, V))) :=
      IsLocalization.map_units _ (s j)
    rw [← IsLocalization.mk'_spec (X.presheaf.stalk (hV.fromSpec y0)) (a j) (s j),
      Ideal.span_singleton_mul_right_unit hu]
  have hgj : ∀ j, ∃ g ∉ y0.asIdeal, j ∈ S →
      (∀ b ∈ (H j).ideal ⟨V, hV⟩, g * b ∈ Ideal.span {a j}) ∧
        (∀ b ∈ Ideal.span {a j}, g * b ∈ (H j).ideal ⟨V, hV⟩) := by
    intro j
    by_cases hj : j ∈ S
    · have heq := hgenx j hj
      obtain ⟨g1, hg1, hg1'⟩ := goodSet_exists_mul_le y0.asIdeal
        (X.presheaf.stalk (hV.fromSpec y0)) (IsNoetherian.noetherian _) heq.le
      obtain ⟨g2, hg2, hg2'⟩ := goodSet_exists_mul_le y0.asIdeal
        (X.presheaf.stalk (hV.fromSpec y0)) (IsNoetherian.noetherian _) heq.ge
      refine ⟨g1 * g2, fun hm => ?_, fun _ => ⟨fun b hb => ?_, fun b hb => ?_⟩⟩
      · rcases y0.2.mem_or_mem hm with h | h
        · exact hg1 h
        · exact hg2 h
      · rw [mul_comm g1, mul_assoc]
        exact Ideal.mul_mem_left _ _ (hg1' b hb)
      · rw [mul_assoc]
        exact Ideal.mul_mem_left _ _ (hg2' b hb)
    · exact ⟨1, fun h => y0.2.ne_top ((Ideal.eq_top_iff_one _).mpr h), fun h => absurd h hj⟩
  choose gj hgj0 hgj1 using hgj
  have ha0 : ∀ j ∈ S, a j ∈ y0.asIdeal := by
    intro j hj
    have hIy : (H j).ideal ⟨V, hV⟩ ≤ y0.asIdeal :=
      (goodSet_fromSpec_mem_support (H j) hV y0).mp (Finset.mem_filter.mp hj).2
    have := hIy ((hgj1 j hj).2 (a j) (Ideal.mem_span_singleton_self _))
    rcases y0.2.mem_or_mem this with h | h
    · exact absurd h (hgj0 j)
    · exact h

  have hindS : ∀ b : S → X.presheaf.stalk (hV.fromSpec y0),
      ∑ i, b i * algebraMap Γ(X, V) _ (a i) ∈ maximalIdeal (X.presheaf.stalk (hV.fromSpec y0)) ^ 2 →
        ∀ i, b i ∈ maximalIdeal (X.presheaf.stalk (hV.fromSpec y0)) := by
    intro b hb i
    let b' : Fin m → X.presheaf.stalk (hV.fromSpec y0) := fun j =>
      if hj : j ∈ S then b ⟨j, hj⟩ * algebraMap Γ(X, V) _ (s j : Γ(X, V)) else 0
    have hsum : ∑ j ∈ S, b' j * zx j = ∑ i : S, b i * algebraMap Γ(X, V) _ (a i) := by
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [b', dif_pos i.2, ← hs i.1]
      rw [mul_assoc, mul_comm (algebraMap _ _ _), IsLocalization.mk'_spec]
    have h1 := hzind b' (by rw [hsum]; exact hb) i.1 (Finset.mem_filter.mp i.2).2
    simp only [b', dif_pos i.2] at h1
    have hu : IsUnit (algebraMap Γ(X, V) (X.presheaf.stalk (hV.fromSpec y0)) (s i : Γ(X, V))) :=
      IsLocalization.map_units _ (s i)
    exact (Ideal.mul_unit_mem_iff_mem _ hu).mp h1

  have hT : ∀ T : Finset (Fin m), ∃ g ∉ y0.asIdeal, T ⊆ S →
      ∀ (q : Ideal Γ(X, V)) [q.IsPrime], g ∉ q → (∀ i : T, a i ∈ q) →
        ∀ (Sq : Type u) [CommRing Sq] [Algebra Γ(X, V) Sq] [IsLocalization.AtPrime Sq q]
          [IsRegularLocalRing Sq],
        ∀ c : T → Sq, ∑ i, c i * algebraMap Γ(X, V) Sq (a i) ∈ maximalIdeal Sq ^ 2 →
          ∀ i, c i ∈ maximalIdeal Sq := by
    intro T
    by_cases hTS : T ⊆ S
    · obtain ⟨g, hg, hg'⟩ := goodSet_exists_indep_nhd hRex.2.2.1 y0.asIdeal
        (X.presheaf.stalk (hV.fromSpec y0)) (fun i : T => a i) (fun i => ha0 i (hTS i.2))
        (goodSet_indep_comp (fun i : S => algebraMap Γ(X, V) _ (a i)) hindS
          (fun i : T => (⟨i.1, hTS i.2⟩ : S))
          (by
            intro i j h
            have h' := congrArg Subtype.val h
            exact Subtype.ext h'))
      exact ⟨g, hg, fun _ => hg'⟩
    · exact ⟨1, fun h => y0.2.ne_top ((Ideal.eq_top_iff_one _).mpr h), fun h => absurd h hTS⟩
  choose gT hgT0 hgT1 using hT

  set O3 : Set X := (⋂ j, (closure ((U₀ : Set X) ∩ (H j).support))ᶜ) ∩
    (closure ((⋂ j, ((H j).support : Set X)ᶜ) ∩ (U₀ : Set X)ᶜ))ᶜ with hO3
  set Osupp : Set X := (⋃ j ∈ Finset.univ.filter (fun j => j ∉ S), ((H j).support : Set X))ᶜ
    with hOsupp
  refine ⟨{x' | IsRegularLocalRing (X.presheaf.stalk x')} ∩ O3 ∩ Osupp ∩
    (⋂ T : Finset (Fin m), (X.basicOpen (gT T) : Set X)) ∩ ⋂ j, (X.basicOpen (gj j) : Set X),
    ?_, ?_, ?_⟩
  · rintro x' ⟨⟨⟨⟨hreg', hO3'⟩, hOsupp'⟩, hT'⟩, hj'⟩
    have hx'V : x' ∈ V := X.basicOpen_le (gT ∅) (Set.mem_iInter.mp hT' ∅)
    obtain ⟨y, rfl⟩ : ∃ y, hV.fromSpec y = x' := by
      rw [← Set.mem_range, hV.range_fromSpec]
      exact hx'V
    have := y.isPrime
    let _ : Algebra Γ(X, V) (X.presheaf.stalk (hV.fromSpec y)) :=
      (X.presheaf.germ V (hV.fromSpec y) (hmemV y)).hom.toAlgebra
    have : IsLocalization.AtPrime (X.presheaf.stalk (hV.fromSpec y)) y.asIdeal :=
      hV.isLocalization_stalk' y (hmemV y)
    have : IsRegularLocalRing (X.presheaf.stalk (hV.fromSpec y)) := hreg'
    have hgTy : ∀ T, gT T ∉ y.asIdeal := fun T =>
      (goodSet_fromSpec_mem_basicOpen hV y _).mp (Set.mem_iInter.mp hT' T)
    have hgjy : ∀ j, gj j ∉ y.asIdeal := fun j =>
      (goodSet_fromSpec_mem_basicOpen hV y _).mp (Set.mem_iInter.mp hj' j)
    have hsuppS : ∀ j, hV.fromSpec y ∈ (H j).support → j ∈ S := by
      intro j hj
      by_contra hjS
      exact hOsupp' (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjS⟩) hj)
    refine ⟨hreg', ⟨fun j => algebraMap Γ(X, V) (X.presheaf.stalk (hV.fromSpec y)) (a j), ?_, ?_⟩, ?_⟩
    · intro j hj V' hxV'
      have hjS := hsuppS j hj
      rw [goodSet_map_germ_eq (H j) V' ⟨V, hV⟩ hxV' (hmemV y)]
      change ((H j).ideal ⟨V, hV⟩).map (algebraMap Γ(X, V) _) = _
      have h1 := goodSet_map_le_of_mul y.asIdeal (X.presheaf.stalk (hV.fromSpec y)) (hgjy j)
        (hgj1 j hjS).1
      have h2 := goodSet_map_le_of_mul y.asIdeal (X.presheaf.stalk (hV.fromSpec y)) (hgjy j)
        (hgj1 j hjS).2
      rw [le_antisymm h1 h2, Ideal.map_span, Set.image_singleton]
    · intro b hb j hj
      set T := Finset.univ.filter (fun j => hV.fromSpec y ∈ (H j).support) with hTdef
      have hTS : T ⊆ S := fun i hi => hsuppS i (Finset.mem_filter.mp hi).2
      have haT : ∀ i : T, a i ∈ y.asIdeal := by
        intro i
        have hIy : (H i).ideal ⟨V, hV⟩ ≤ y.asIdeal :=
          (goodSet_fromSpec_mem_support (H i) hV y).mp (Finset.mem_filter.mp i.2).2
        have := hIy ((hgj1 i (hTS i.2)).2 (a i) (Ideal.mem_span_singleton_self _))
        rcases y.2.mem_or_mem this with h | h
        · exact absurd h (hgjy i)
        · exact h
      exact hgT1 T hTS y.asIdeal (hgTy T) haT (X.presheaf.stalk (hV.fromSpec y)) (fun i => b i)
        (by convert hb using 1; exact Finset.sum_coe_sort T (fun i => b i * algebraMap _ _ (a i)))
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    · intro y' hy'
      constructor
      · intro hU j hjs
        exact (Set.mem_iInter.mp hO3'.1 j)
          (hy'.mem_closed isClosed_closure (subset_closure ⟨hU, hjs⟩))
      · intro hj
        by_contra hU
        exact hO3'.2 (hy'.mem_closed isClosed_closure
          (subset_closure ⟨Set.mem_iInter.mpr hj, hU⟩))
  · refine (((((Excellent.isOpen_regularLocus_of_isExcellentScheme hX.2.2.1).inter ?_).inter ?_).inter
      ?_).inter ?_)
    · exact (isOpen_iInter_of_finite fun j => isClosed_closure.isOpen_compl).inter
        isClosed_closure.isOpen_compl
    · exact (isClosed_biUnion_finset fun j _ => (H j).support.isClosed).isOpen_compl
    · exact isOpen_iInter_of_finite fun T => (X.basicOpen (gT T)).isOpen
    · exact isOpen_iInter_of_finite fun j => (X.basicOpen (gj j)).isOpen
  · refine ⟨⟨⟨⟨hreg, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · refine Set.mem_iInter.mpr fun j hc => ?_
      obtain ⟨y, ⟨hyU, hyS⟩, hyx⟩ :=
        goodSet_exists_specializes U₀.isOpen (H j).support.isClosed hc
      exact (hgen y hyx).mp hyU j hyS
    · intro hc
      obtain ⟨y, ⟨hyW, hyU⟩, hyx⟩ := goodSet_exists_specializes
        (isOpen_iInter_of_finite fun j => (H j).support.isClosed.isOpen_compl)
        U₀.isOpen.isClosed_compl hc
      exact hyU ((hgen y hyx).mpr (Set.mem_iInter.mp hyW))
    · intro hc
      obtain ⟨j, hj, hjs⟩ := Set.mem_iUnion₂.mp hc
      exact (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjs⟩)
    · exact Set.mem_iInter.mpr fun T => (goodSet_fromSpec_mem_basicOpen hV y0 _).mpr (hgT0 T)
    · exact Set.mem_iInter.mpr fun j => (goodSet_fromSpec_mem_basicOpen hV y0 _).mpr (hgj0 j)

end Main

section NatCast

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace

variable {X : Scheme.{u}}

private lemma goodSet_natCast_eq_zero_iff (x : X) (n : ℕ) :
    (n : X.residueField x) = 0 ↔
      (n : X.presheaf.stalk x) ∈ maximalIdeal (X.presheaf.stalk x) := by
  rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
  rfl

theorem goodSet_natCast_mem {p₀ d : ℕ} (hX : ExcellentHypotheses d X)
    (hres : ResidueCharacteristicsZeroOrAtLeast p₀ X) (U₀ : X.Opens) {m : ℕ}
    (H : Fin m → X.IdealSheafData) (U₁ : X.Opens) (hU₁ : ∀ x, x ∈ U₁ ↔ boundaryGoodAt U₀ H x)
    (h0 : ∀ x : X, ringChar (X.residueField x) = 0 → x ∈ U₁) (x : X) (hx : x ∉ U₁) :
    ∃ p : ℕ, p.Prime ∧ p₀ ≤ p ∧ ∀ (V : X.affineOpens) (hxV : x ∈ V.1),
      ((p : ℕ) : X.presheaf.stalk x) ∈
        Ideal.map (X.presheaf.germ V.1 x hxV).hom ((goodSetBad U₁).ideal V) := by
  classical
  have hchar : ∀ z : X, z ∉ U₁ → (ringChar (X.residueField z)).Prime := by
    intro z hz
    have hne : ringChar (X.residueField z) ≠ 0 := fun h => hz (h0 z h)
    exact (CharP.char_is_prime_or_zero (R := X.residueField z) (ringChar _)).resolve_right hne
  refine ⟨ringChar (X.residueField x), hchar x hx, ?_, ?_⟩
  · rcases hres x with h | h
    · exact absurd (h0 x h) hx
    · exact h
  rintro ⟨V, hV⟩ hxV
  have hVa : IsAffineOpen V := hV
  have hRn : IsNoetherianRing Γ(X, V) :=
    Excellent.isNoetherianRing_affineOpen_of_excellent hX.2.2.1 ⟨V, hV⟩
  have hmemV : ∀ y : PrimeSpectrum Γ(X, V), hVa.fromSpec y ∈ V := by
    intro y
    rw [← SetLike.mem_coe, ← hVa.range_fromSpec]
    exact Set.mem_range_self y
  obtain ⟨y0, rfl⟩ : ∃ y0, hVa.fromSpec y0 = x := ⟨_, hVa.fromSpec_primeIdealOf ⟨x, hxV⟩⟩
  have := y0.isPrime

  have hcast : ∀ (y : PrimeSpectrum Γ(X, V)) (n : ℕ),
      (n : X.residueField (hVa.fromSpec y)) = 0 → (n : Γ(X, V)) ∈ y.asIdeal := by
    intro y n hn
    have := y.isPrime
    let _ : Algebra Γ(X, V) (X.presheaf.stalk (hVa.fromSpec y)) :=
      (X.presheaf.germ V (hVa.fromSpec y) (hmemV y)).hom.toAlgebra
    have : IsLocalization.AtPrime (X.presheaf.stalk (hVa.fromSpec y)) y.asIdeal :=
      hVa.isLocalization_stalk' y (hmemV y)
    rw [goodSet_natCast_eq_zero_iff] at hn
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (X.presheaf.stalk (hVa.fromSpec y))
      y.asIdeal, map_natCast]
    exact hn
  set p := ringChar (X.residueField (hVa.fromSpec y0)) with hp
  have hpy0 : (p : Γ(X, V)) ∈ y0.asIdeal := hcast y0 p (ringChar.Nat.cast_ringChar)

  set Z : Set (PrimeSpectrum Γ(X, V)) := {y | hVa.fromSpec y ∉ U₁} with hZdef
  have hZ : IsClosed Z :=
    U₁.isOpen.isClosed_compl.preimage hVa.fromSpec.continuous
  obtain ⟨S, hSf, hScl, hSirr, hZS⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  have key : ∀ C ∈ S, ∃ f : Γ(X, V), f ∉ y0.asIdeal ∧ ∀ y ∈ C, (p : Γ(X, V)) * f ∈ y.asIdeal := by
    intro C hC
    obtain ⟨η, hη⟩ := QuasiSober.sober (hSirr C hC) (hScl C hC)
    have hηZ : η ∈ Z := by rw [hZS]; exact ⟨C, hC, hη.mem⟩
    have hle : ∀ y ∈ C, η.asIdeal ≤ y.asIdeal := fun y hy =>
      (PrimeSpectrum.le_iff_specializes η y).mpr (hη.specializes hy)
    by_cases hy0C : y0 ∈ C
    · refine ⟨1, fun h => y0.2.ne_top ((Ideal.eq_top_iff_one _).mpr h), fun y hy => ?_⟩
      rw [mul_one]
      set ℓ := ringChar (X.residueField (hVa.fromSpec η)) with hℓ
      have hℓp : ℓ.Prime := hchar _ hηZ
      have hℓη : (ℓ : Γ(X, V)) ∈ η.asIdeal := hcast η ℓ (ringChar.Nat.cast_ringChar)
      have hℓy0 : (ℓ : Γ(X, V)) ∈ y0.asIdeal := hle y0 hy0C hℓη
      have hpℓ : p = ℓ := by
        by_contra hne
        have hcop : Nat.Coprime p ℓ :=
          (Nat.coprime_primes (hchar _ hx) hℓp).mpr hne
        have hic : IsCoprime (p : ℤ) (ℓ : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
        obtain ⟨u, v, huv⟩ := hic.map (Int.castRingHom Γ(X, V))
        have h1 : (1 : Γ(X, V)) ∈ y0.asIdeal := by
          rw [← huv]
          simp only [eq_intCast, Int.cast_natCast]
          exact y0.asIdeal.add_mem (y0.asIdeal.mul_mem_left _ hpy0)
            (y0.asIdeal.mul_mem_left _ hℓy0)
        exact y0.2.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
      rw [hpℓ]
      exact hle y hy hℓη
    · have hnle : ¬ η.asIdeal ≤ y0.asIdeal := by
        intro h
        apply hy0C
        have hsp : η ⤳ y0 := (PrimeSpectrum.le_iff_specializes η y0).mp h
        rw [← hη.def]
        exact hsp.mem_closure
      obtain ⟨f, hfη, hfy0⟩ := SetLike.not_le_iff_exists.mp hnle
      exact ⟨f, hfy0, fun y hy => y.asIdeal.mul_mem_left _ (hle y hy hfη)⟩
  choose! fC hfC1 hfC2 using key
  set F : Γ(X, V) := ∏ C ∈ hSf.toFinset, fC C with hF
  have hFy0 : F ∉ y0.asIdeal := by
    intro hm
    obtain ⟨C, hC, hCm⟩ := (y0.2.prod_mem_iff).mp hm
    exact hfC1 C ((Set.Finite.mem_toFinset hSf).mp hC) hCm
  have hpF : (p : Γ(X, V)) * F ∈ (goodSetBad U₁).ideal ⟨V, hV⟩ := by
    simp only [goodSetBad, Scheme.IdealSheafData.vanishingIdeal_ideal]
    rw [PrimeSpectrum.mem_vanishingIdeal]
    intro y hy
    have hyZ : y ∈ Z := hy
    rw [hZS] at hyZ
    obtain ⟨C, hC, hyC⟩ := hyZ
    have hCf : C ∈ hSf.toFinset := (Set.Finite.mem_toFinset hSf).mpr hC
    rw [hF, ← Finset.mul_prod_erase _ _ hCf, ← mul_assoc]
    exact y.asIdeal.mul_mem_right _ (hfC2 C hC y hyC)
  let _ : Algebra Γ(X, V) (X.presheaf.stalk (hVa.fromSpec y0)) :=
    (X.presheaf.germ V (hVa.fromSpec y0) hxV).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk (hVa.fromSpec y0)) y0.asIdeal :=
    hVa.isLocalization_stalk' y0 hxV
  change ((p : ℕ) : X.presheaf.stalk (hVa.fromSpec y0)) ∈
    Ideal.map (algebraMap Γ(X, V) _) ((goodSetBad U₁).ideal ⟨V, hV⟩)
  have hu : IsUnit (algebraMap Γ(X, V) (X.presheaf.stalk (hVa.fromSpec y0)) F) :=
    IsLocalization.map_units _ (⟨F, hFy0⟩ : y0.asIdeal.primeCompl)
  obtain ⟨u, hu'⟩ := hu
  have heq : ((p : ℕ) : X.presheaf.stalk (hVa.fromSpec y0)) =
      ↑u⁻¹ * algebraMap Γ(X, V) _ ((p : Γ(X, V)) * F) := by
    rw [map_mul, map_natCast, ← hu', mul_comm, mul_assoc, Units.mul_inv, mul_one]
  rw [heq]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hpF)

end NatCast

end LargeCharacteristic.Mixed

end
