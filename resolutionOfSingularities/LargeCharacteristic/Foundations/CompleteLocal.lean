import LargeCharacteristic.SeriesParameters

noncomputable section

namespace LargeCharacteristic

open IsLocalRing MvPowerSeries

theorem krull_iInf_sup_pow {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (I : Ideal A) : ⨅ N : ℕ, (I ⊔ maximalIdeal A ^ N) = I := by
  refine le_antisymm (fun x hx => ?_) (le_iInf fun N => le_sup_left)
  have hbot := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R := A) (M := A ⧸ I)
    (maximalIdeal A) (maximalIdeal.isMaximal A).ne_top
  have hmem : Ideal.Quotient.mk I x ∈
      (⨅ N : ℕ, maximalIdeal A ^ N • ⊤ : Submodule A (A ⧸ I)) := by
    refine (Submodule.mem_iInf _).2 fun N => ?_
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 ((Submodule.mem_iInf _).1 hx N)
    have hy0 : Ideal.Quotient.mk I y = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hy
    rw [map_add, hy0, zero_add]
    have hz1 : Ideal.Quotient.mk I z = z • (1 : A ⧸ I) := by
      rw [Algebra.smul_def, mul_one]
      rfl
    rw [hz1]
    exact Submodule.smul_mem_smul hz Submodule.mem_top
  rw [hbot, Submodule.mem_bot] at hmem
  exact Ideal.Quotient.eq_zero_iff_mem.1 hmem

private theorem completeLocal_sup_stabilizes {R : Type*} [CommRing R] (K : Ideal R)
    [IsArtinianRing (R ⧸ K)] (F : ℕ → Ideal R) (hF : Antitone F) :
    ∃ M, ∀ n, M ≤ n → F n ⊔ K = F M ⊔ K := by
  let G : ℕ →o (Ideal (R ⧸ K))ᵒᵈ :=
    ⟨fun n => OrderDual.toDual ((F n).map (Ideal.Quotient.mk K)),
      fun a b hab => Ideal.map_mono (hF hab)⟩
  obtain ⟨M, hM⟩ := IsArtinian.monotone_stabilizes G
  refine ⟨M, fun n hn => ?_⟩
  have h : (F M).map (Ideal.Quotient.mk K) = (F n).map (Ideal.Quotient.mk K) := hM n hn
  have h2 := congrArg (Ideal.comap (Ideal.Quotient.mk K)) h
  have hk : Ideal.comap (Ideal.Quotient.mk K) ⊥ = K := by
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, hk] at h2
  exact h2.symm

private theorem completeLocal_isArtinianRing_quotient_pow {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (n : ℕ) : IsArtinianRing (R ⧸ maximalIdeal R ^ n) := by
  rcases n with _ | n
  · rw [pow_zero, Ideal.one_eq_top]
    have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Ideal.Quotient.subsingleton_iff.2 rfl
    infer_instance
  · apply IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing
    refine ⟨⟨(maximalIdeal.isMaximal R).isPrime, Ideal.pow_le_self (Nat.succ_ne_zero n)⟩,
      fun q hq _ => ?_⟩
    have := hq.1
    exact Ideal.IsPrime.le_of_pow_le hq.2

private theorem completeLocal_pow_smul_top {R : Type*} [CommRing R] (J : Ideal R) (n : ℕ) :
    J ^ n • (⊤ : Submodule R R) = J ^ n := by
  rw [smul_eq_mul, Ideal.mul_top]

theorem chevalley_exists_le {D : Type*} [CommRing D] [IsNoetherianRing D] [IsLocalRing D]
    [IsAdicComplete (maximalIdeal D) D] (A : ℕ → Ideal D) (hA : Antitone A) (r : ℕ) :
    ∃ M, A M ≤ (⨅ n, A n) ⊔ maximalIdeal D ^ r := by
  classical
  have hstab : ∀ k, ∃ M, ∀ n, M ≤ n → A n ⊔ maximalIdeal D ^ k = A M ⊔ maximalIdeal D ^ k :=
    fun k => by
      have := completeLocal_isArtinianRing_quotient_pow (R := D) k
      exact completeLocal_sup_stabilizes _ A hA
  choose Mk hMk using hstab
  have hE : ∀ k n, A (Mk k) ⊔ maximalIdeal D ^ k ≤ A n ⊔ maximalIdeal D ^ k := fun k n => by
    rcases le_total (Mk k) n with h | h
    · rw [hMk k n h]
    · exact sup_le_sup_right (hA h) _
  have hstep : ∀ k (y : D), ∃ z : D, y ∈ A (Mk k) ⊔ maximalIdeal D ^ k →
      z ∈ A (Mk (k + 1)) ⊔ maximalIdeal D ^ (k + 1) ∧ y - z ∈ maximalIdeal D ^ k := by
    intro k y
    by_cases hy : y ∈ A (Mk k) ⊔ maximalIdeal D ^ k
    · have hn1 := hMk k (max (Mk k) (Mk (k + 1))) (le_max_left _ _)
      have hn2 := hMk (k + 1) (max (Mk k) (Mk (k + 1))) (le_max_right _ _)
      rw [← hn1] at hy
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
      refine ⟨a, fun _ => ⟨?_, by simpa using hb⟩⟩
      rw [← hn2]
      exact Ideal.mem_sup_left ha
    · exact ⟨0, fun h => absurd h hy⟩
  choose g hg using hstep
  by_contra hcon
  simp only [not_exists] at hcon
  obtain ⟨x0, hx0A, hx0⟩ := SetLike.not_le_iff_exists.1 (hcon (Mk r))
  let f : ℕ → D := fun j => Nat.rec x0 (fun j y => g (r + j) y) j
  have hf0 : f 0 = x0 := rfl
  have hfs : ∀ j, f (j + 1) = g (r + j) (f j) := fun j => rfl
  have hfmem : ∀ j, f j ∈ A (Mk (r + j)) ⊔ maximalIdeal D ^ (r + j) := by
    intro j
    induction j with
    | zero => simpa [hf0] using Ideal.mem_sup_left hx0A
    | succ j ih => rw [hfs]; exact (hg (r + j) (f j) ih).1
  have hdiff : ∀ j, f j - f (j + 1) ∈ maximalIdeal D ^ (r + j) := fun j => by
    rw [hfs]; exact (hg (r + j) (f j) (hfmem j)).2
  have hcauchy : ∀ a b, a ≤ b → f a - f b ∈ maximalIdeal D ^ (r + a) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      have h1 : f b - f (b + 1) ∈ maximalIdeal D ^ (r + a) :=
        Ideal.pow_le_pow_right (by omega) (hdiff b)
      have := add_mem ih h1
      rwa [sub_add_sub_cancel] at this
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := maximalIdeal D) inferInstance (f := f)
    (fun {a b} hab => by
      rw [SModEq.sub_mem, completeLocal_pow_smul_top]
      exact Ideal.pow_le_pow_right (by omega) (hcauchy a b hab))
  have hL' : ∀ n, f n - L ∈ maximalIdeal D ^ n := fun n => by
    have := SModEq.sub_mem.1 (hL n)
    rwa [completeLocal_pow_smul_top] at this
  have hLA : L ∈ ⨅ n, A n := by
    refine (Submodule.mem_iInf _).2 fun n => ?_
    rw [← krull_iInf_sup_pow (A n)]
    refine (Submodule.mem_iInf _).2 fun s => ?_
    have hle : A n ⊔ maximalIdeal D ^ (r + s) ≤ A n ⊔ maximalIdeal D ^ s :=
      sup_le_sup_left (Ideal.pow_le_pow_right (by omega)) _
    have h1 : f s ∈ A n ⊔ maximalIdeal D ^ s := hle (hE (r + s) n (hfmem s))
    have h2 : f s - L ∈ A n ⊔ maximalIdeal D ^ s := Ideal.mem_sup_right (hL' s)
    have := sub_mem h1 h2
    rwa [sub_sub_cancel] at this
  apply hx0
  have h3 : x0 - L ∈ maximalIdeal D ^ r := by
    have ha := hcauchy 0 r (Nat.zero_le r)
    rw [add_zero, hf0] at ha
    have := add_mem ha (hL' r)
    rwa [sub_add_sub_cancel] at this
  have hL1 : L ∈ (⨅ n, A n) ⊔ maximalIdeal D ^ r := Submodule.mem_sup_left hLA
  have hL2 : x0 - L ∈ (⨅ n, A n) ⊔ maximalIdeal D ^ r := Submodule.mem_sup_right h3
  have := add_mem hL1 hL2
  rwa [add_sub_cancel] at this

theorem completeNakayama_span_eq_top {S E : Type*} [CommRing S] [AddCommGroup E] [Module S E]
    (I : Ideal S) (hI : I.FG) [IsAdicComplete I S]
    (hE : ⨅ N : ℕ, I ^ N • (⊤ : Submodule S E) = ⊥) {s : ℕ} (e : Fin s → E)
    (he : Submodule.span S (Set.range e) ⊔ I • (⊤ : Submodule S E) = ⊤) :
    Submodule.span S (Set.range e) = ⊤ := by
  classical
  have hstep : ∀ (k : ℕ) (x : E), ∃ c : Fin s → S, (∀ i, c i ∈ I ^ k) ∧
      (x ∈ I ^ k • (⊤ : Submodule S E) →
        x - ∑ i, c i • e i ∈ I ^ (k + 1) • (⊤ : Submodule S E)) := by
    intro k x
    by_cases hx : x ∈ I ^ k • (⊤ : Submodule S E)
    · rw [← he, Submodule.smul_sup, ← Submodule.mul_smul, ← pow_succ] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨a, ha, rfl⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ e y).1 hy
      refine ⟨a, ha, fun _ => ?_⟩
      rw [Finsupp.sum_fintype _ _ (fun i => zero_smul S (e i))]
      simpa using hz
    · exact ⟨0, fun i => zero_mem _, fun h => absurd h hx⟩
  choose c hcI hcx using hstep
  refine eq_top_iff.2 fun x _ => ?_
  let ξ : ℕ → E := fun k => Nat.rec x (fun k y => y - ∑ i, c k y i • e i) k
  have hξs : ∀ k, ξ (k + 1) = ξ k - ∑ i, c k (ξ k) i • e i := fun k => rfl
  have hξ : ∀ k, ξ k ∈ I ^ k • (⊤ : Submodule S E) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [hξs]; exact hcx k (ξ k) ih
  let P : ℕ → Fin s → S := fun n i => ∑ k ∈ Finset.range n, c k (ξ k) i
  have hsum : ∀ n, x = ∑ i, P n i • e i + ξ n := by
    intro n
    induction n with
    | zero => simp [P]; rfl
    | succ n ih =>
      have hP : ∀ i, P (n + 1) i = P n i + c n (ξ n) i := fun i => Finset.sum_range_succ _ _
      simp only [hP, add_smul, Finset.sum_add_distrib, hξs]
      rw [ih]
      abel
  have hcauchy : ∀ i, ∃ L : S, ∀ n, P n i ≡ L [SMOD (I ^ n • ⊤ : Submodule S S)] := fun i =>
    IsPrecomplete.prec (I := I) inferInstance (f := fun n => P n i) (fun {a b} hab => by
      rw [SModEq.sub_mem, completeLocal_pow_smul_top]
      have h := Finset.sum_range_add_sum_Ico (fun k => c k (ξ k) i) hab
      have hmem : ∑ k ∈ Finset.Ico a b, c k (ξ k) i ∈ I ^ a :=
        Ideal.sum_mem _ fun k hk => Ideal.pow_le_pow_right (Finset.mem_Ico.1 hk).1 (hcI k _ i)
      have : P a i - P b i = -∑ k ∈ Finset.Ico a b, c k (ξ k) i := by
        simp only [P]; rw [← h]; ring
      rw [this]
      exact neg_mem hmem)
  choose L hL using hcauchy
  have hzero : x - ∑ i, L i • e i ∈ ⨅ N : ℕ, I ^ N • (⊤ : Submodule S E) := by
    refine (Submodule.mem_iInf _).2 fun n => ?_
    have hrw : x - ∑ i, L i • e i = ∑ i, (P n i - L i) • e i + ξ n := by
      conv_lhs => rw [hsum n]
      simp only [sub_smul, Finset.sum_sub_distrib]
      abel
    rw [hrw]
    refine add_mem (Submodule.sum_mem _ fun i _ => ?_) (hξ n)
    have h := SModEq.sub_mem.1 (hL i n)
    rw [completeLocal_pow_smul_top] at h
    exact Submodule.smul_mem_smul h Submodule.mem_top
  rw [hE, Submodule.mem_bot, sub_eq_zero] at hzero
  rw [hzero]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem finite_of_coefficientField {D : Type*} [CommRing D] [IsNoetherianRing D] [IsLocalRing D]
    [IsAdicComplete (maximalIdeal D) D] (ι : ResidueField D →+* D)
    (hι : ∀ c, residue D (ι c) = c) {n : ℕ} (t : Fin n → D) (ht : ∀ i, t i ∈ maximalIdeal D)
    (hfin : IsArtinianRing (D ⧸ Ideal.span (Set.range t)))
    (Φ : MvPowerSeries (Fin n) (ResidueField D) →+* D) (hΦ : Φ.comp C = ι)
    (hΦX : ∀ i, Φ (X i) = t i) : Φ.Finite := by
  classical
  let _ : Algebra (MvPowerSeries (Fin n) (ResidueField D)) D := Φ.toAlgebra
  have halg : ∀ a, algebraMap (MvPowerSeries (Fin n) (ResidueField D)) D a = Φ a := fun _ => rfl
  have hΦC : ∀ c, Φ (C c) = ι c := fun c => by rw [← hΦ]; rfl
  have hXt : (algebraMap (MvPowerSeries (Fin n) (ResidueField D)) D ∘ X) = t := funext hΦX
  have hItop : Ideal.span (Set.range (X : Fin n → MvPowerSeries (Fin n) (ResidueField D))) •
      (⊤ : Submodule (MvPowerSeries (Fin n) (ResidueField D)) D) =
      (Ideal.span (Set.range t)).restrictScalars (MvPowerSeries (Fin n) (ResidueField D)) := by
    rw [Ideal.smul_top_eq_map, Ideal.map_span, ← Set.range_comp, hXt]
  have hmap : Ideal.span (Set.range t) ≤ maximalIdeal D := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact ht i
  have hE : ⨅ N : ℕ, Ideal.span (Set.range (X : Fin n → MvPowerSeries (Fin n) (ResidueField D))) ^ N
      • (⊤ : Submodule (MvPowerSeries (Fin n) (ResidueField D)) D) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hm : ∀ N : ℕ, x ∈ maximalIdeal D ^ N := fun N => by
      have h := (Submodule.mem_iInf _).1 hx N
      rw [Ideal.smul_top_eq_map, Ideal.map_pow, Ideal.map_span, ← Set.range_comp, hXt] at h
      exact Ideal.pow_right_mono hmap N h
    have hk := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal D)
      (maximalIdeal.isMaximal D).ne_top
    have hx' : x ∈ ⨅ N : ℕ, maximalIdeal D ^ N := (Submodule.mem_iInf _).2 hm
    rw [hk] at hx'
    exact hx'
  have hgen : ∀ i : ℕ, ∃ F : Set D, F.Finite ∧ ∀ x : D,
      x ∈ Submodule.span (MvPowerSeries (Fin n) (ResidueField D)) F ⊔
        (maximalIdeal D ^ i).restrictScalars (MvPowerSeries (Fin n) (ResidueField D)) := by
    intro i
    induction i with
    | zero => exact ⟨∅, Set.finite_empty, fun x => Submodule.mem_sup_right (by simp)⟩
    | succ i ih =>
      obtain ⟨F, hF, hFx⟩ := ih
      obtain ⟨G, hG⟩ := (IsNoetherian.noetherian (maximalIdeal D ^ i) :
        (maximalIdeal D ^ i).FG)
      refine ⟨F ∪ ↑G, hF.union G.finite_toSet, fun x => ?_⟩
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hFx x)
      have hz' : z ∈ Submodule.span D (G : Set D) := by rw [hG]; exact hz
      obtain ⟨f, -, rfl⟩ := Submodule.mem_span_finset.1 hz'
      refine add_mem (Submodule.mem_sup_left (Submodule.span_mono Set.subset_union_left hy))
        (Submodule.sum_mem _ fun g hg => ?_)
      have hgm : g ∈ maximalIdeal D ^ i := by
        rw [← hG]; exact Submodule.subset_span hg
      have hsplit : f g • g = (C (residue D (f g)) : MvPowerSeries (Fin n) (ResidueField D)) • g +
          (f g - ι (residue D (f g))) * g := by
        rw [smul_eq_mul, Algebra.smul_def, halg, hΦC]
        ring
      rw [hsplit]
      refine add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _
        (Submodule.subset_span (Or.inr hg)))) (Submodule.mem_sup_right ?_)
      show (f g - ι (residue D (f g))) * g ∈ maximalIdeal D ^ (i + 1)
      rw [pow_succ']
      refine Ideal.mul_mem_mul ?_ hgm
      rw [← residue_eq_zero_iff, map_sub, hι, sub_self]
  have := hfin
  obtain ⟨N0, hN0⟩ := IsLocalRing.exists_maximalIdeal_pow_le_of_isArtinianRing_quotient
    (Ideal.span (Set.range t))
  obtain ⟨F, hF, hFx⟩ := hgen N0
  obtain ⟨s, e, -, hrange⟩ := hF.fin_param
  have hI : (Ideal.span (Set.range (X : Fin n → MvPowerSeries (Fin n) (ResidueField D)))).FG :=
    Submodule.fg_span (Set.finite_range _)
  have he : Submodule.span (MvPowerSeries (Fin n) (ResidueField D)) (Set.range e) ⊔
      Ideal.span (Set.range (X : Fin n → MvPowerSeries (Fin n) (ResidueField D))) •
        (⊤ : Submodule (MvPowerSeries (Fin n) (ResidueField D)) D) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    rw [hItop, hrange]
    have hle : Submodule.span (MvPowerSeries (Fin n) (ResidueField D)) F ⊔
        (maximalIdeal D ^ N0).restrictScalars (MvPowerSeries (Fin n) (ResidueField D)) ≤
        Submodule.span (MvPowerSeries (Fin n) (ResidueField D)) F ⊔
        (Ideal.span (Set.range t)).restrictScalars (MvPowerSeries (Fin n) (ResidueField D)) :=
      sup_le_sup_left (fun y hy => hN0 hy) _
    exact hle (hFx x)
  have hspan := completeNakayama_span_eq_top _ hI hE e he
  change Module.Finite (MvPowerSeries (Fin n) (ResidueField D)) D
  refine ⟨⟨Finset.univ.image e, ?_⟩⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact hspan

section Flat

variable {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
  [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
  [Module.Flat A B]

theorem flatLocal_comap_map_eq (I : Ideal A) :
    (I.map (algebraMap A B)).comap (algebraMap A B) = I := by
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact Ideal.comap_map_eq_self_of_faithfullyFlat I

theorem flatLocal_exists_comap_pow_le (N : ℕ) :
    ∃ M : ℕ, (maximalIdeal B ^ M).comap (algebraMap A B) ≤ maximalIdeal A ^ N := by
  have := completeLocal_isArtinianRing_quotient_pow (R := A) N
  let F : ℕ → Ideal A := fun M =>
    ((maximalIdeal A ^ N).map (algebraMap A B) ⊔ maximalIdeal B ^ M).comap (algebraMap A B)
  have hF : Antitone F := fun a b hab =>
    Ideal.comap_mono (sup_le_sup_left (Ideal.pow_le_pow_right hab) _)
  obtain ⟨M, hM⟩ := completeLocal_sup_stabilizes (maximalIdeal A ^ N) F hF
  refine ⟨M, ?_⟩
  have hle : ∀ n, maximalIdeal A ^ N ≤ F n := fun n => Ideal.map_le_iff_le_comap.1 le_sup_left
  have hkey : F M ≤ maximalIdeal A ^ N := by
    intro x hx
    rw [← flatLocal_comap_map_eq (B := B) (maximalIdeal A ^ N), Ideal.mem_comap,
      ← krull_iInf_sup_pow ((maximalIdeal A ^ N).map (algebraMap A B))]
    refine (Submodule.mem_iInf _).2 fun n => ?_
    have h1 := hM (max M n) (le_max_left _ _)
    rw [sup_eq_left.2 (hle _), sup_eq_left.2 (hle _)] at h1
    have hx' : x ∈ F (max M n) := by rw [h1]; exact hx
    exact Ideal.mem_comap.1 (hF (le_max_right M n) hx')
  exact (Ideal.comap_mono le_sup_right).trans hkey

theorem flatLocal_quotient_pow_bijective
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (hres : Function.Bijective (ResidueField.map (algebraMap A B))) (N : ℕ) :
    (maximalIdeal B ^ N).comap (algebraMap A B) = maximalIdeal A ^ N ∧
      ∀ y : B, ∃ x : A, y - algebraMap A B x ∈ maximalIdeal B ^ N := by
  have hpow : ∀ n, (maximalIdeal A ^ n).map (algebraMap A B) = maximalIdeal B ^ n := fun n => by
    rw [Ideal.map_pow, hm]
  refine ⟨by rw [← hpow, flatLocal_comap_map_eq], ?_⟩
  have hlift : ∀ b : B, ∃ a : A, b - algebraMap A B a ∈ maximalIdeal B := fun b => by
    obtain ⟨c, hc⟩ := hres.2 (residue B b)
    obtain ⟨a, rfl⟩ := residue_surjective c
    refine ⟨a, ?_⟩
    rw [ResidueField.map_residue] at hc
    rw [← residue_eq_zero_iff, map_sub, hc, sub_self]
  induction N with
  | zero => intro y; exact ⟨0, by simp⟩
  | succ N ih =>
    intro y
    obtain ⟨x, hx⟩ := ih y
    rw [← hpow N] at hx
    have key : ∀ z ∈ (maximalIdeal A ^ N).map (algebraMap A B), ∃ x' ∈ maximalIdeal A ^ N,
        z - algebraMap A B x' ∈ maximalIdeal B ^ (N + 1) := by
      intro z hz
      change z ∈ Ideal.span _ at hz
      induction hz using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨a, ha, rfl⟩ := hu
        exact ⟨a, ha, by simp⟩
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add u v _ _ hu hv =>
        obtain ⟨a, ha, hua⟩ := hu
        obtain ⟨b, hb, hvb⟩ := hv
        refine ⟨a + b, add_mem ha hb, ?_⟩
        have := add_mem hua hvb
        rw [map_add]
        convert this using 1
        ring
      | smul c u _ hu =>
        obtain ⟨a, ha, hua⟩ := hu
        obtain ⟨a', ha'⟩ := hlift c
        refine ⟨a' * a, Ideal.mul_mem_left _ _ ha, ?_⟩
        have h1 : c * (u - algebraMap A B a) ∈ maximalIdeal B ^ (N + 1) :=
          Ideal.mul_mem_left _ _ hua
        have h2 : (c - algebraMap A B a') * algebraMap A B a ∈ maximalIdeal B ^ (N + 1) := by
          rw [pow_succ']
          refine Ideal.mul_mem_mul ha' ?_
          rw [← hpow N]
          exact Ideal.mem_map_of_mem _ ha
        have := add_mem h1 h2
        rw [smul_eq_mul, map_mul]
        convert this using 1
        ring
    obtain ⟨x', _, hx'⟩ := key _ hx
    refine ⟨x + x', ?_⟩
    rw [map_add]
    convert hx' using 1
    ring

end Flat

end LargeCharacteristic

end
