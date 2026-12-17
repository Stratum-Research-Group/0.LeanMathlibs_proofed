import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.Foundations.CoefficientFields

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic

namespace Excellent

section

variable {p : ℕ} [Fact p.Prime]

theorem dualDerivations_charP_residueField {S : Type*} [CommRing S] [IsLocalRing S] [CharP S p] :
    CharP (ResidueField S) p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime), ← map_natCast (residue S),
    CharP.cast_eq_zero, map_zero]

def dualDerivations_kerSubring {A K : Type*} [CommRing A] [CommRing K] (f : A →+* K) (E : A →+ K)
    (hE : ∀ a b, E (a * b) = f a * E b + f b * E a) : Subring A where
  carrier := {x | E x = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [hE, ha, hb, mul_zero, mul_zero, add_zero]
  one_mem' := by
    have h := hE 1 1
    simp only [mul_one, map_one, one_mul] at h
    show E 1 = 0
    linear_combination -h
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, add_zero]
  zero_mem' := by
    show E 0 = 0
    exact map_zero E
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [map_neg, ha, neg_zero]

theorem dualDerivations_mem_kerSubring {A K : Type*} [CommRing A] [CommRing K] (f : A →+* K)
    (E : A →+ K) (hE : ∀ a b, E (a * b) = f a * E b + f b * E a) {x : A} :
    x ∈ dualDerivations_kerSubring f E hE ↔ E x = 0 := Iff.rfl

theorem dualDerivations_linearIndependent {R : Type*} [CommRing R] [IsLocalRing R]
    {τ : Type*} [Fintype τ] [DecidableEq τ] (x : τ → R) (hx : ∀ i, x i ∈ maximalIdeal R)
    (E : τ → R →+ ResidueField R)
    (hE : ∀ i a b, E i (a * b) = residue R a * E i b + residue R b * E i a)
    (hEx : ∀ i j, E i (x j) = if j = i then 1 else 0) :
    LinearIndependent (ResidueField R) (fun i => (maximalIdeal R).toCotangent ⟨x i, hx i⟩) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  choose a ha using fun j => residue_surjective (c j)
  have hmem : ∑ j, a j * x j ∈ maximalIdeal R :=
    Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hx j)
  have heq : (⟨∑ j, a j * x j, hmem⟩ : maximalIdeal R) =
      ∑ j, a j • (⟨x j, hx j⟩ : maximalIdeal R) := by
    ext1
    simp [smul_eq_mul]
  have hsq : ∑ j, a j * x j ∈ maximalIdeal R ^ 2 := by
    refine (Ideal.toCotangent_eq_zero (maximalIdeal R) ⟨_, hmem⟩).mp ?_
    rw [heq, map_sum]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans hc
    rw [map_smul, ← ha j, ← IsLocalRing.ResidueField.algebraMap_eq, algebraMap_smul]
  have hkill : ∀ y ∈ maximalIdeal R ^ 2, E i y = 0 := by
    intro y hy
    rw [pow_two] at hy
    refine Submodule.mul_induction_on hy (fun a' ha' b' hb' => ?_) (fun a' b' ha' hb' => ?_)
    · rw [hE, (residue_eq_zero_iff a').mpr ha', (residue_eq_zero_iff b').mpr hb']
      ring
    · rw [map_add, ha', hb', add_zero]
  have h1 := hkill _ hsq
  rw [map_sum, Finset.sum_eq_single i] at h1
  · rw [hE, hEx, if_pos rfl, (residue_eq_zero_iff _).mpr (hx i), ha] at h1
    simpa using h1
  · intro j _ hj
    rw [hE, hEx, if_neg hj, (residue_eq_zero_iff _).mpr (hx j)]
    ring
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem dualDerivations_exists_maximal {k : Type*} [Field k] [CharP k p] {ι : Type*}
    (c : ι → k) :
    ∃ B : Set k, B ⊆ Set.range c ∧ IsPIndependent p (Subtype.val : B → k) ∧
      ∀ j, c j ∈ PBasis.combinations p (Subtype.val : B → k) := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨B, hB⟩ := zorn_subset
    {B : Set k | B ⊆ Set.range c ∧ IsPIndependent p (Subtype.val : B → k)}
    (by
      intro C hCS hC
      by_cases hne : C.Nonempty
      · exact ⟨⋃₀ C, ⟨Set.sUnion_subset fun s hs => (hCS hs).1,
          PBasis.isPIndependent_sUnion hC hne fun s hs => (hCS hs).2⟩,
          fun s hs => Set.subset_sUnion_of_mem hs⟩
      · refine ⟨∅, ⟨Set.empty_subset _, isPIndependent_of_isEmpty hp.ne_zero _⟩, fun s hs => ?_⟩
        exact absurd ⟨s, hs⟩ hne)
  refine ⟨B, hB.1.1, hB.1.2, fun j => ?_⟩
  by_contra hy
  have hy' : c j ∉ PBasis.combSubfield (p := p) (Subtype.val : B → k) := hy
  have hins := PBasis.isPIndependent_insert hB.1.2 hy'
  have hsub : insert (c j) B ⊆ B :=
    hB.2 ⟨Set.insert_subset (Set.mem_range_self j) hB.1.1, hins⟩ (Set.subset_insert _ B)
  exact hy' (PBasis.mem_combinations (⟨c j, hsub (Set.mem_insert _ B)⟩ : B))

open Classical in

theorem dualDerivations_setup {S : Type u} [CommRing S] [IsLocalRing S] [CharP S p]
    [CharP (ResidueField S) p] [IsAdicComplete (maximalIdeal S) S] {ι : Type*} (b : ι → S) :
    ∃ (B : Set (ResidueField S)) (g : B → ι) (σ : ResidueField S →+* S)
      (δ : B → Derivation ℤ (ResidueField S) (ResidueField S)),
      (∀ x, residue S (b (g x)) = x) ∧
      (∀ j, residue S (b j) ∈ PBasis.combinations p (Subtype.val : B → ResidueField S)) ∧
      (∀ c, residue S (σ c) = c) ∧ (∀ x : B, σ x = b (g x)) ∧
      (∀ x y : B, δ x y = if y = x then 1 else 0) ∧ (∀ x c, δ x (c ^ p) = 0) := by
  classical
  obtain ⟨B, hBr, hBi, hBc⟩ :=
    dualDerivations_exists_maximal (p := p) (fun j => residue S (b j))
  have hg : ∀ x : B, ∃ j, residue S (b j) = x := fun x => hBr x.2
  choose g hg using hg
  obtain ⟨P, hBP, hP⟩ := PBasis.exists_isPBasis_superset hBi
  let b' : P → S := fun x => if h : (x : ResidueField S) ∈ B then b (g ⟨x, h⟩)
    else (residue_surjective (x : ResidueField S)).choose
  have hb' : ∀ x, residue S (b' x) = x := by
    intro x
    by_cases h : (x : ResidueField S) ∈ B
    · simp only [b', dif_pos h, hg]
    · simp only [b', dif_neg h]
      exact (residue_surjective _).choose_spec
  obtain ⟨σ, ⟨hσ1, hσ2⟩, -⟩ := coefficientField_existsUnique hP b' hb'
  have hδ : ∀ x : B, ∃ D : Derivation ℤ (ResidueField S) (ResidueField S),
      (∀ y : P, D y = if y = ⟨x, hBP x.2⟩ then 1 else 0) ∧ ∀ c, D (c ^ p) = 0 :=
    fun x => hP.exists_dualDerivation _
  choose δ hδ1 hδ2 using hδ
  refine ⟨B, g, σ, δ, hg, hBc, hσ1, fun x => ?_, fun x y => ?_, hδ2⟩
  · have h := hσ2 ⟨x, hBP x.2⟩
    simp only [b', dif_pos x.2] at h
    exact h
  · have h := hδ1 x ⟨y, hBP y.2⟩
    by_cases hxy : y = x
    · subst hxy
      simpa using h
    · rw [h, if_neg, if_neg hxy]
      intro h'
      exact hxy (Subtype.ext (by simpa using congrArg Subtype.val h'))

theorem dualDerivations_sub_mem {S : Type*} [CommRing S] [IsLocalRing S]
    (σ : ResidueField S →+* S) (hσ : ∀ c, residue S (σ c) = c) (a : S) :
    a - σ (residue S a) ∈ maximalIdeal S := by
  rw [← residue_eq_zero_iff, map_sub, hσ, sub_self]

def dualDerivations_coeffMap {τ k : Type*} [CommRing k] (δ : Derivation ℤ k k)
    (f : MvPowerSeries τ k) : MvPowerSeries τ k :=
  fun α => δ (MvPowerSeries.coeff α f)

theorem dualDerivations_coeff_coeffMap {τ k : Type*} [CommRing k] (δ : Derivation ℤ k k)
    (f : MvPowerSeries τ k) (α : τ →₀ ℕ) :
    MvPowerSeries.coeff α (dualDerivations_coeffMap δ f) = δ (MvPowerSeries.coeff α f) :=
  rfl

def dualDerivations_ofAdd {A : Type*} [CommRing A] (f : A → A) (hadd : ∀ a b, f (a + b) = f a + f b)
    (hl : ∀ a b, f (a * b) = a * f b + b * f a) : Derivation ℤ A A :=
  Derivation.mk' (AddMonoidHom.mk' f hadd).toIntLinearMap (fun a b => by
    show f (a * b) = a * f b + b * f a
    exact hl a b)

theorem dualDerivations_ofAdd_apply {A : Type*} [CommRing A] (f : A → A) (hadd) (hl) (a : A) :
    dualDerivations_ofAdd f hadd hl a = f a := rfl

def dualDerivations_coeffDerivation {τ k : Type*} [CommRing k] (δ : Derivation ℤ k k) :=
  dualDerivations_ofAdd (A := MvPowerSeries τ k) (dualDerivations_coeffMap δ) (fun f g => by
        ext α
        rw [map_add, dualDerivations_coeff_coeffMap, dualDerivations_coeff_coeffMap,
          dualDerivations_coeff_coeffMap, map_add, map_add]) (fun f g => by
    classical
    ext α
    show MvPowerSeries.coeff α (dualDerivations_coeffMap δ (f * g)) = MvPowerSeries.coeff α
      (f * dualDerivations_coeffMap δ g + g * dualDerivations_coeffMap δ f)
    rw [mul_comm g, dualDerivations_coeff_coeffMap, MvPowerSeries.coeff_mul, map_sum, map_add, MvPowerSeries.coeff_mul,
      MvPowerSeries.coeff_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [dualDerivations_coeff_coeffMap, dualDerivations_coeff_coeffMap]
    ring)

theorem dualDerivations_coeff_coeffDerivation {τ k : Type*} [CommRing k] (δ : Derivation ℤ k k)
    (f : MvPowerSeries τ k) (α : τ →₀ ℕ) :
    MvPowerSeries.coeff α (dualDerivations_coeffDerivation δ f) = δ (MvPowerSeries.coeff α f) :=
  rfl

theorem dualDerivations_coeffDerivation_C {τ k : Type*} [CommRing k] (δ : Derivation ℤ k k)
    (c : k) : dualDerivations_coeffDerivation (τ := τ) δ (MvPowerSeries.C c) =
      MvPowerSeries.C (δ c) := by
  classical
  ext α
  rw [dualDerivations_coeff_coeffDerivation, MvPowerSeries.coeff_C, MvPowerSeries.coeff_C]
  split_ifs <;> simp

theorem dualDerivations_coeffDerivation_X {τ k : Type*} [CommRing k] (δ : Derivation ℤ k k)
    (m : τ) : dualDerivations_coeffDerivation δ (MvPowerSeries.X m : MvPowerSeries τ k) = 0 := by
  classical
  ext α
  rw [dualDerivations_coeff_coeffDerivation, MvPowerSeries.coeff_X]
  split_ifs <;> simp

def dualDerivations_transport {P S : Type*} [CommRing P] [CommRing S] (e : P ≃+* S)
    (D : Derivation ℤ P P) : Derivation ℤ S S :=
  Derivation.mk' (AddMonoidHom.mk' (fun x => e (D (e.symm x))) (fun x y => by
      rw [map_add, map_add, map_add])).toIntLinearMap (fun x y => by
    show e (D (e.symm (x * y))) = x • e (D (e.symm y)) + y • e (D (e.symm x))
    rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      e.apply_symm_apply, e.apply_symm_apply, smul_eq_mul, smul_eq_mul])

theorem dualDerivations_transport_apply {P S : Type*} [CommRing P] [CommRing S] (e : P ≃+* S)
    (D : Derivation ℤ P P) (x : S) : dualDerivations_transport e D x = e (D (e.symm x)) := rfl

theorem dualDerivations_sum_apply {A : Type*} [CommRing A] {α : Type*} (s : Finset α)
    (D : α → Derivation ℤ A A) (x : A) : (∑ l ∈ s, D l) x = ∑ l ∈ s, D l x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem dualDerivations_exists_parameters {S : Type*} [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] {τ : Type*} [Fintype τ] (u : τ → S) (hu : ∀ j, u j ∈ maximalIdeal S)
    (hli : LinearIndependent (ResidueField S)
      (fun j => (maximalIdeal S).toCotangent ⟨u j, hu j⟩)) :
    ∃ (t : Fin (Module.finrank (ResidueField S) (CotangentSpace S)) → S)
      (k : τ → Fin (Module.finrank (ResidueField S) (CotangentSpace S))),
      Function.Injective k ∧ (∀ j, t (k j) = u j) ∧ Ideal.span (Set.range t) = maximalIdeal S := by
  classical
  set v := fun j => (maximalIdeal S).toCotangent ⟨u j, hu j⟩ with hv
  set W := Submodule.span (ResidueField S) (Set.range v) with hW
  let bq := Module.finBasis (ResidueField S) (CotangentSpace S ⧸ W)
  have hlift : ∀ i, ∃ y : maximalIdeal S, W.mkQ ((maximalIdeal S).toCotangent y) = bq i := by
    intro i
    obtain ⟨w, hw⟩ := W.mkQ_surjective (bq i)
    obtain ⟨y, rfl⟩ := (maximalIdeal S).toCotangent_surjective w
    exact ⟨y, hw⟩
  choose y hy using hlift
  let T : τ ⊕ Fin (Module.finrank (ResidueField S) (CotangentSpace S ⧸ W)) → maximalIdeal S :=
    Sum.elim (fun j => ⟨u j, hu j⟩) y
  have hcard : Fintype.card (τ ⊕ Fin (Module.finrank (ResidueField S) (CotangentSpace S ⧸ W))) =
      Module.finrank (ResidueField S) (CotangentSpace S) := by
    rw [Fintype.card_sum, Fintype.card_fin, ← finrank_span_eq_card hli, add_comm,
      Submodule.finrank_quotient_add_finrank]
  let e := Fintype.equivFinOfCardEq hcard
  have hspan : Submodule.span S (Set.range T) = ⊤ := by
    rw [← CotangentSpace.span_image_eq_top_iff]
    set Sp := Submodule.span (ResidueField S) ((maximalIdeal S).toCotangent '' Set.range T)
      with hSp
    have hWS : W ≤ Sp := by
      rw [hW, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨T (Sum.inl j), ⟨Sum.inl j, rfl⟩, rfl⟩
    have hmap : Sp.map W.mkQ = ⊤ := by
      rw [eq_top_iff, ← bq.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨_, Submodule.subset_span ⟨T (Sum.inr i), ⟨Sum.inr i, rfl⟩, rfl⟩, hy i⟩
    have h := Submodule.comap_map_mkQ W Sp
    rw [hmap, Submodule.comap_top, sup_eq_right.mpr hWS] at h
    exact h.symm
  refine ⟨fun i => (T (e.symm i) : S), fun j => e (Sum.inl j), fun j j' h => ?_, fun j => ?_, ?_⟩
  · simpa using e.injective h
  · simp [T]
  · have h := congrArg (Submodule.map (maximalIdeal S).subtype) hspan
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h
    refine Eq.trans ?_ h
    show Submodule.span S _ = Submodule.span S _
    congr 1
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨T (e.symm i), ⟨e.symm i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨e i, by simp⟩

def dualDerivations_toInt {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) : Derivation ℤ A A :=
  Derivation.mk' D.toLinearMap.toAddMonoidHom.toIntLinearMap (fun a b => by
    show D (a * b) = a • D b + b • D a
    exact D.leibniz a b)

theorem dualDerivations_toInt_apply {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (a : A) : dualDerivations_toInt D a = D a := rfl

open Classical in

theorem dualDerivations_of_independent {S : Type u} [CommRing S] [IsRegularLocalRing S]
    [IsAdicComplete (maximalIdeal S) S] {ι : Type*} [DecidableEq ι] (b : ι → S)
    (B : Set (ResidueField S)) (g : B → ι) (σ : ResidueField S →+* S)
    (δ : B → Derivation ℤ (ResidueField S) (ResidueField S))
    (hg : ∀ x, residue S (b (g x)) = x) (hσ : ∀ c, residue S (σ c) = c)
    (hσg : ∀ x : B, σ x = b (g x)) (hδ : ∀ x y : B, δ x y = if y = x then 1 else 0)
    [Finite {j // j ∉ Set.range g}]
    (hli : LinearIndependent (ResidueField S) (fun j : {j // j ∉ Set.range g} =>
      (maximalIdeal S).toCotangent ⟨b j - σ (residue S (b j)), dualDerivations_sub_mem σ hσ _⟩)) :
    ∃ d : ι → Derivation ℤ S S, ∀ i j, d i (b j) = if j = i then 1 else 0 := by
  classical
  let _ : Fintype {j // j ∉ Set.range g} := Fintype.ofFinite _
  have hginj : Function.Injective g := fun x y h => Subtype.ext (by rw [← hg x, ← hg y, h])
  obtain ⟨t, k, hk, htk, ht⟩ := dualDerivations_exists_parameters
    (fun j : {j // j ∉ Set.range g} => b j - σ (residue S (b j)))
    (fun j => dualDerivations_sub_mem σ hσ _) hli
  have htm : ∀ i, t i ∈ maximalIdeal S := fun i => ht ▸ Ideal.subset_span ⟨i, rfl⟩
  have hn : ringKrullDim S = (Module.finrank (ResidueField S) (CotangentSpace S) : WithBot ℕ∞) :=
    ((IsRegularLocalRing.iff_finrank_cotangentSpace S).mp inferInstance).symm
  obtain ⟨Φ, ⟨hΦC, hΦX, -⟩, -⟩ := substitution_existsUnique σ (maximalIdeal S) t htm
  have hbij := cohen_bijective σ hσ hn t ht Φ hΦC hΦX
  let Ψ := RingEquiv.ofBijective Φ hbij
  have hΨC : ∀ c, Ψ (MvPowerSeries.C c) = σ c := fun c => RingHom.congr_fun hΦC c
  have hΨX : ∀ i, Ψ (MvPowerSeries.X i) = t i := hΦX
  let δ' : ι → Derivation ℤ (ResidueField S) (ResidueField S) := fun j =>
    if h : ∃ x, g x = j then δ h.choose else 0
  let dP := fun i => dualDerivations_coeffDerivation
        (τ := Fin (Module.finrank (ResidueField S) (CotangentSpace S))) (δ' i) +
      ∑ l : {j // j ∉ Set.range g}, (MvPowerSeries.C ((if (l : ι) = i then 1 else 0) -
        δ' i (residue S (b l))) : MvPowerSeries (Fin (Module.finrank (ResidueField S)
          (CotangentSpace S))) (ResidueField S)) •
        dualDerivations_toInt (MvPowerSeries.pderiv (R := (ResidueField S)) (k l))
  have hdPC : ∀ i c, dP i (MvPowerSeries.C c) = MvPowerSeries.C (δ' i c) := by
    intro i c
    simp only [dP, Derivation.add_apply, dualDerivations_sum_apply, Derivation.smul_apply]
    rw [Finset.sum_eq_zero, add_zero]
    · exact dualDerivations_coeffDerivation_C _ _
    intro l _
    show _ • MvPowerSeries.pderiv (R := (ResidueField S)) (k l) (MvPowerSeries.C c) = 0
    rw [MvPowerSeries.pderiv_C, smul_zero]
  have hdPX : ∀ i (l : {j // j ∉ Set.range g}), dP i (MvPowerSeries.X (k l)) =
      MvPowerSeries.C ((if (l : ι) = i then 1 else 0) - δ' i (residue S (b l))) := by
    intro i l
    simp only [dP, Derivation.add_apply, dualDerivations_sum_apply, Derivation.smul_apply]
    rw [show dualDerivations_coeffDerivation (δ' i) (MvPowerSeries.X (k l)) = 0 from
      dualDerivations_coeffDerivation_X _ _, zero_add, Finset.sum_eq_single l]
    · show _ • MvPowerSeries.pderiv (R := (ResidueField S)) (k l) (MvPowerSeries.X (k l)) = _
      rw [MvPowerSeries.pderiv_X_self, smul_eq_mul, mul_one]
    · intro l' _ hl'
      show _ • MvPowerSeries.pderiv (R := (ResidueField S)) (k l') (MvPowerSeries.X (k l)) = 0
      rw [MvPowerSeries.pderiv_X_of_ne (hk.ne (Ne.symm hl')), smul_zero]
    · intro h
      exact absurd (Finset.mem_univ l) h
  have hδ' : ∀ i (x : B), δ' i x = if g x = i then 1 else 0 := by
    intro i x
    by_cases h : ∃ x', g x' = i
    · have hc := h.choose_spec
      simp only [δ', dif_pos h, hδ]
      by_cases hx : g x = i
      · rw [if_pos hx, if_pos]
        exact hginj (hx.trans hc.symm)
      · rw [if_neg hx, if_neg]
        intro hx'
        apply hx
        rw [hx']
        exact hc
    · simp only [δ', dif_neg h, Derivation.zero_apply]
      rw [if_neg]
      exact fun hx => h ⟨x, hx⟩
  have hcancel : ∀ a c : ResidueField S, a + (c - a) = c := fun a c => by ring
  refine ⟨fun i => dualDerivations_transport Ψ (dP i), fun i j => ?_⟩
  rw [dualDerivations_transport_apply]
  by_cases hj : ∃ x, g x = j
  · obtain ⟨x, rfl⟩ := hj
    have hsymm : Ψ.symm (b (g x)) = MvPowerSeries.C (x : ResidueField S) := by
      rw [RingEquiv.symm_apply_eq, hΨC, hσg]
    rw [hsymm, hdPC, hΨC, hδ']
    split_ifs <;> simp
  · let l : {j // j ∉ Set.range g} := ⟨j, fun h => hj h⟩
    have hsymm : Ψ.symm (b j) = MvPowerSeries.C (residue S (b j)) + MvPowerSeries.X (k l) := by
      rw [RingEquiv.symm_apply_eq, map_add, hΨC, hΨX, htk]
      show b j = σ (residue S (b j)) + (b j - σ (residue S (b j)))
      ring
    rw [hsymm, map_add, hdPC, hdPX, ← map_add, hΨC]
    show σ (δ' i (residue S (b j)) + ((if j = i then 1 else 0) - δ' i (residue S (b j)))) = _
    rw [hcancel]
    split_ifs <;> simp

def dualDerivations_sqz {A K : Type*} [CommRing A] [CommRing K] (f : A →+* K) (d : A →+ K)
    (hd : ∀ a b, d (a * b) = f a * d b + f b * d a) : A →+* TrivSqZeroExt K K where
  toFun a := TrivSqZeroExt.inl (f a) + TrivSqZeroExt.inr (d a)
  map_one' := by
    have h := hd 1 1
    simp only [mul_one, map_one, one_mul] at h
    have h1 : d 1 = 0 := by linear_combination -h
    ext <;> simp [h1]
  map_mul' a b := by
    ext
    · simp
    · simp [hd]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext <;> simp

theorem dualDerivations_sqz_fst {A K : Type*} [CommRing A] [CommRing K] (f : A →+* K) (d : A →+ K)
    (hd : ∀ a b, d (a * b) = f a * d b + f b * d a) (a : A) :
    (dualDerivations_sqz f d hd a).fst = f a := by
  simp [dualDerivations_sqz]

theorem dualDerivations_sqz_snd {A K : Type*} [CommRing A] [CommRing K] (f : A →+* K) (d : A →+ K)
    (hd : ∀ a b, d (a * b) = f a * d b + f b * d a) (a : A) :
    (dualDerivations_sqz f d hd a).snd = d a := by
  simp [dualDerivations_sqz]

theorem dualDerivations_exists_quotient {S : Type*} [CommRing S] {τ : Type*} (b : τ → S)
    (J : Ideal (MvPolynomial τ S))
    (hJ : J = Ideal.span (Set.range fun i => MvPolynomial.X i ^ p - MvPolynomial.C (b i)))
    [IsLocalRing (MvPolynomial τ S ⧸ J)]
    (G : S →+* TrivSqZeroExt (ResidueField (MvPolynomial τ S ⧸ J))
      (ResidueField (MvPolynomial τ S ⧸ J)))
    (hG : ∀ a, (G a).fst = residue _ (Ideal.Quotient.mk J (MvPolynomial.C a)))
    (hGb : ∀ i, (G (b i)).snd = 0) (v : τ → ResidueField (MvPolynomial τ S ⧸ J))
    (hp0 : (p : ResidueField (MvPolynomial τ S ⧸ J)) = 0) :
    ∃ E : (MvPolynomial τ S ⧸ J) →+ ResidueField (MvPolynomial τ S ⧸ J),
      (∀ x y, E (x * y) = residue _ x * E y + residue _ y * E x) ∧
      (∀ a, E (Ideal.Quotient.mk J (MvPolynomial.C a)) = (G a).snd) ∧
      (∀ i, E (Ideal.Quotient.mk J (MvPolynomial.X i)) = v i) := by
  classical
  have hp := (Fact.out : p.Prime)
  let Gh := MvPolynomial.eval₂Hom G (fun i => TrivSqZeroExt.inl
    (residue _ (Ideal.Quotient.mk J (MvPolynomial.X i))) + TrivSqZeroExt.inr (v i))
  have hGX : ∀ i, Gh (MvPolynomial.X i) = TrivSqZeroExt.inl
      (residue _ (Ideal.Quotient.mk J (MvPolynomial.X i))) + TrivSqZeroExt.inr (v i) :=
    fun i => MvPolynomial.eval₂Hom_X' _ _ _
  have hGC : ∀ a, Gh (MvPolynomial.C a) = G a := fun a => MvPolynomial.eval₂Hom_C _ _ _
  have hker' : Ideal.span (Set.range fun i => MvPolynomial.X i ^ p - MvPolynomial.C (b i)) ≤
      RingHom.ker Gh := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_pow, hGX, hGC]
    have hXp : Ideal.Quotient.mk J (MvPolynomial.X i) ^ p =
        Ideal.Quotient.mk J (MvPolynomial.C (b i)) := by
      rw [← map_pow]
      exact Ideal.Quotient.eq.mpr (hJ ▸ Ideal.subset_span ⟨i, rfl⟩)
    ext
    · rw [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_pow, hG, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, ← map_pow, hXp, sub_self,
        TrivSqZeroExt.fst_zero]
    · rw [TrivSqZeroExt.snd_sub, hGb, sub_zero, TrivSqZeroExt.snd_pow, TrivSqZeroExt.snd_zero,
        nsmul_eq_mul, hp0, zero_mul]
  have hker : J ≤ RingHom.ker Gh := fun x hx => hker' (hJ ▸ hx)
  let L := Ideal.Quotient.lift J Gh (fun a ha => hker ha)
  have hL : ∀ P, L (Ideal.Quotient.mk J P) = Gh P := fun P => Ideal.Quotient.lift_mk _ _ _
  have hfst : ∀ x, (L x).fst = residue _ x := by
    intro x
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hL]
    induction P using MvPolynomial.induction_on with
    | C a => rw [hGC, hG]
    | add P Q hP hQ => rw [RingHom.map_add, TrivSqZeroExt.fst_add, hP, hQ, RingHom.map_add, RingHom.map_add]
    | mul_X P i hP =>
      rw [map_mul, TrivSqZeroExt.fst_mul, hP, hGX, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, map_mul, map_mul]
  refine ⟨AddMonoidHom.mk' (fun x => (L x).snd) (fun x y => by
    rw [RingHom.map_add, TrivSqZeroExt.snd_add]), fun x y => ?_, fun a => ?_, fun i => ?_⟩
  · show (L (x * y)).snd = _ * (L y).snd + _ * (L x).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst, smul_eq_mul, op_smul_eq_mul]
    ring
  · show (L _).snd = _
    rw [hL, hGC]
  · show (L _).snd = _
    rw [hL, hGX, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

theorem dualDerivations_cotangentForm {S : Type*} [CommRing S] [IsLocalRing S]
    (σ : ResidueField S →+* S) (hσ : ∀ c, residue S (σ c) = c)
    (φ : CotangentSpace S →ₗ[ResidueField S] ResidueField S) :
    ∃ D : S →+ ResidueField S, (∀ a b, D (a * b) = residue S a * D b + residue S b * D a) ∧
      (∀ c, D (σ c) = 0) ∧
      ∀ (x : S) (hx : x ∈ maximalIdeal S), D x = φ ((maximalIdeal S).toCotangent ⟨x, hx⟩) := by
  have hsm : ∀ a, a - σ (residue S a) ∈ maximalIdeal S := dualDerivations_sub_mem σ hσ
  let f : S → ResidueField S := fun a => φ ((maximalIdeal S).toCotangent ⟨_, hsm a⟩)
  have hsmul : ∀ (c : S) (y : maximalIdeal S),
      residue S c • (maximalIdeal S).toCotangent y =
        (maximalIdeal S).toCotangent (σ (residue S c) • y) := by
    intro c y
    rw [map_smul, ← algebraMap_smul (ResidueField S) (σ (residue S c)),
      IsLocalRing.ResidueField.algebraMap_eq, hσ]
  refine ⟨AddMonoidHom.mk' f (fun a b => ?_), fun a b => ?_, fun c => ?_, fun x hx => ?_⟩
  · show φ _ = φ _ + φ _
    rw [← map_add, ← map_add]
    congr 2
    ext1
    simp only [map_add, Submodule.coe_add]
    ring
  · show φ _ = residue S a * φ _ + residue S b * φ _
    rw [← smul_eq_mul (residue S a), ← smul_eq_mul (residue S b), ← map_smul φ, ← map_smul φ,
      ← map_add φ, hsmul, hsmul, ← map_add]
    congr 1
    rw [Ideal.toCotangent_eq]
    have h : a * b - σ (residue S (a * b)) -
        ((σ (residue S a) • (⟨_, hsm b⟩ : maximalIdeal S) +
          σ (residue S b) • (⟨_, hsm a⟩ : maximalIdeal S) : maximalIdeal S) : S) =
        (a - σ (residue S a)) * (b - σ (residue S b)) := by
      simp only [Submodule.coe_add, Submodule.coe_smul, smul_eq_mul, map_mul]
      ring
    rw [h, pow_two]
    exact Ideal.mul_mem_mul (hsm a) (hsm b)
  · show φ _ = 0
    have h : (⟨σ c - σ (residue S (σ c)), hsm _⟩ : maximalIdeal S) = 0 := by
      ext1
      simp [hσ]
    rw [h, map_zero, map_zero]
  · show φ _ = φ _
    congr 2
    ext1
    simp [(residue_eq_zero_iff x).mpr hx]

theorem dualDerivations_pow_sum {A k : Type*} [CommRing A] [CharP A p] [CommRing k]
    (ψ : k →+* A) {B' : Type*} (w : B' → A) (a : (B' →₀ ℕ) →₀ k) :
    (a.sum fun μ c => ψ c * μ.prod fun x n => w x ^ n) ^ p =
      a.sum fun μ c => ψ (c ^ p) * μ.prod fun x n => (w x ^ p) ^ n := by
  rw [← frobenius_def, map_finsuppSum]
  refine Finsupp.sum_congr fun μ _ => ?_
  rw [map_mul, map_finsuppProd, frobenius_def, map_pow]
  congr 1
  refine Finsupp.prod_congr fun x _ => ?_
  rw [frobenius_def, ← pow_mul, ← pow_mul, mul_comm]

theorem dualDerivations_sum_mem {A k : Type*} [CommRing A] [Zero k] (Rs : Subring A) (ψ : k → A)
    {B' : Type*} (w : B' → A) (a : (B' →₀ ℕ) →₀ k) (hψ : ∀ c, ψ c ∈ Rs)
    (hw : ∀ μ ∈ a.support, ∀ x ∈ μ.support, w x ∈ Rs) :
    (a.sum fun μ c => ψ c * μ.prod fun x n => w x ^ n) ∈ Rs := by
  refine Rs.sum_mem fun μ hμ => Rs.mul_mem (hψ _) (Rs.prod_mem fun x hx => Rs.pow_mem ?_ _)
  exact hw μ hμ x hx

theorem dualDerivations_map_combination {k A : Type*} [CommRing k] [CommRing A] (σ : k →+* A)
    {B' : Type*} (c : B' → k) (a : (B' →₀ ℕ) →₀ k) :
    σ (PBasis.combination p c a) = a.sum fun μ e => σ (e ^ p) * μ.prod fun x n => σ (c x) ^ n := by
  unfold PBasis.combination PBasis.monomial
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun μ _ => ?_
  rw [map_mul, map_finsuppProd]
  simp only [map_pow]

open Classical in

theorem dualDerivations_independent_of_regular {S : Type u} [CommRing S] [IsRegularLocalRing S]
    [CharP S p] [CharP (ResidueField S) p] {s : ℕ} (b : Fin s → S)
    (J : Ideal (MvPolynomial (Fin s) S))
    (hJ : J = Ideal.span (Set.range fun i => MvPolynomial.X i ^ p - MvPolynomial.C (b i)))
    [IsRegularLocalRing (MvPolynomial (Fin s) S ⧸ J)]
    (B : Set (ResidueField S)) (g : B → Fin s) (σ : ResidueField S →+* S)
    (hg : ∀ x, residue S (b (g x)) = x)
    (hBc : ∀ j, residue S (b j) ∈ PBasis.combinations p (Subtype.val : B → ResidueField S))
    (hσ : ∀ c, residue S (σ c) = c) (hσg : ∀ x : B, σ x = b (g x)) :
    LinearIndependent (ResidueField S) (fun j : {j // j ∉ Set.range g} =>
      (maximalIdeal S).toCotangent ⟨b j - σ (residue S (b j)), dualDerivations_sub_mem σ hσ _⟩) := by
  classical
  have hp := (Fact.out : p.Prime)
  have hρ : ∀ a, algebraMap S (MvPolynomial (Fin s) S ⧸ J) a =
      Ideal.Quotient.mk J (MvPolynomial.C a) := fun a => rfl
  have hz : ∀ l, Ideal.Quotient.mk J (MvPolynomial.X l) ^ p =
      algebraMap S (MvPolynomial (Fin s) S ⧸ J) (b l) := by
    intro l
    rw [hρ, ← map_pow]
    exact Ideal.Quotient.eq.mpr (hJ ▸ Ideal.subset_span ⟨l, rfl⟩)
  have hint : Algebra.IsIntegral S (MvPolynomial (Fin s) S ⧸ J) := ⟨fun x => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction P using MvPolynomial.induction_on with
    | C a => rw [← hρ]; exact isIntegral_algebraMap
    | add P Q hP hQ => rw [map_add]; exact hP.add hQ
    | mul_X P l hP =>
      rw [map_mul]
      refine hP.mul ⟨Polynomial.X ^ p - Polynomial.C (b l),
        Polynomial.monic_X_pow_sub_C _ hp.ne_zero, ?_⟩
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hz, sub_self]⟩
  have hmR : ∀ a ∈ maximalIdeal S, algebraMap S (MvPolynomial (Fin s) S ⧸ J) a ∈
      maximalIdeal (MvPolynomial (Fin s) S ⧸ J) := by
    have hmax := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := S)
      (maximalIdeal (MvPolynomial (Fin s) S ⧸ J))
    have heq := IsLocalRing.eq_maximalIdeal hmax
    intro a ha
    rw [← heq] at ha
    exact ha
  let θ : S →+* ResidueField (MvPolynomial (Fin s) S ⧸ J) :=
    (residue _).comp (algebraMap S (MvPolynomial (Fin s) S ⧸ J))
  have hθ : ∀ a, θ a = θ (σ (residue S a)) := by
    intro a
    rw [← sub_eq_zero, ← map_sub]
    exact (residue_eq_zero_iff _).mpr (hmR _ (dualDerivations_sub_mem σ hσ a))
  have hRp : CharP (MvPolynomial (Fin s) S ⧸ J) p := by
    rw [CharP.charP_iff_prime_eq_zero hp, ← map_natCast (algebraMap S (MvPolynomial (Fin s) S ⧸ J)),
      CharP.cast_eq_zero, map_zero]
  have hkp : CharP (ResidueField (MvPolynomial (Fin s) S ⧸ J)) p :=
    dualDerivations_charP_residueField
  have hp0 : (p : ResidueField (MvPolynomial (Fin s) S ⧸ J)) = 0 := CharP.cast_eq_zero _ p
  have hdim : Module.finrank (ResidueField (MvPolynomial (Fin s) S ⧸ J))
      (CotangentSpace (MvPolynomial (Fin s) S ⧸ J)) ≤
      Module.finrank (ResidueField S) (CotangentSpace S) := by
    have hR := (IsRegularLocalRing.iff_finrank_cotangentSpace
      (MvPolynomial (Fin s) S ⧸ J)).mp inferInstance
    have hS := (IsRegularLocalRing.iff_finrank_cotangentSpace S).mp inferInstance
    let K := RingHom.ker (algebraMap S (MvPolynomial (Fin s) S ⧸ J))
    let f := RingHom.kerLift (algebraMap S (MvPolynomial (Fin s) S ⧸ J))
    let _ : Algebra (S ⧸ K) (MvPolynomial (Fin s) S ⧸ J) := f.toAlgebra
    have : IsScalarTower S (S ⧸ K) (MvPolynomial (Fin s) S ⧸ J) :=
      IsScalarTower.of_algebraMap_eq (fun a => (RingHom.kerLift_mk _ a).symm)
    have : Algebra.IsIntegral (S ⧸ K) (MvPolynomial (Fin s) S ⧸ J) :=
      ⟨fun x => (Algebra.IsIntegral.isIntegral (R := S) x).tower_top⟩
    have h1 := ringKrullDim_eq_of_isIntegral (A := S ⧸ K) (B := MvPolynomial (Fin s) S ⧸ J)
      (RingHom.kerLift_injective _)
    have h2 := ringKrullDim_quotient_le K
    have h3 : (Module.finrank (ResidueField (MvPolynomial (Fin s) S ⧸ J))
        (CotangentSpace (MvPolynomial (Fin s) S ⧸ J)) : WithBot ℕ∞) ≤
        (Module.finrank (ResidueField S) (CotangentSpace S) : WithBot ℕ∞) := by
      rw [hR, hS, ← h1]
      exact h2
    exact_mod_cast h3

  let v : {j // j ∉ Set.range g} → CotangentSpace S := fun j =>
    (maximalIdeal S).toCotangent ⟨b j - σ (residue S (b j)), dualDerivations_sub_mem σ hσ _⟩
  let W := Submodule.span (ResidueField S) (Set.range v)
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl W
  let bC := Module.finBasis (ResidueField S) C'
  let φ : Fin (Module.finrank (ResidueField S) C') → CotangentSpace S →ₗ[ResidueField S]
      ResidueField S := fun i => (bC.coord i).comp (Submodule.projectionOnto C' W hC'.symm)
  have hφW : ∀ i (w : CotangentSpace S), w ∈ W → φ i w = 0 := by
    intro i w hw
    show bC.coord i (Submodule.projectionOnto C' W hC'.symm
      ((⟨w, hw⟩ : W) : CotangentSpace S)) = 0
    rw [Submodule.projectionOnto_apply_right, map_zero]
  have hφC : ∀ i i', φ i (bC i' : CotangentSpace S) = if i' = i then 1 else 0 := by
    intro i i'
    show bC.coord i (Submodule.projectionOnto C' W hC'.symm (bC i' : CotangentSpace S)) = _
    rw [Submodule.projectionOnto_apply_left, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
  have hxl : ∀ i, ∃ y : maximalIdeal S, (maximalIdeal S).toCotangent y = (bC i : CotangentSpace S) :=
    fun i => (maximalIdeal S).toCotangent_surjective _
  choose xs hxs using hxl
  choose a ha using hBc
  let hh : Fin s → MvPolynomial (Fin s) S ⧸ J := fun j => (a j).sum fun μ c =>
    algebraMap S (MvPolynomial (Fin s) S ⧸ J) (σ c) *
      μ.prod fun x n => Ideal.Quotient.mk J (MvPolynomial.X (g x)) ^ n
  have hhres : ∀ j, residue _ (hh j) = residue _ (Ideal.Quotient.mk J (MvPolynomial.X j)) := by
    intro j
    have h1 : hh j ^ p = algebraMap S (MvPolynomial (Fin s) S ⧸ J) (σ (residue S (b j))) := by
      have e0 := dualDerivations_pow_sum (p := p) ((algebraMap S (MvPolynomial (Fin s) S ⧸ J)).comp σ)
        (fun x : B => Ideal.Quotient.mk J (MvPolynomial.X (g x))) (a j)
      have e1 := dualDerivations_map_combination (p := p)
        ((algebraMap S (MvPolynomial (Fin s) S ⧸ J)).comp σ) (Subtype.val : B → ResidueField S) (a j)
      simp only [RingHom.comp_apply] at e0 e1
      rw [← (ha j).2, e1]
      show ((a j).sum fun μ c => algebraMap S (MvPolynomial (Fin s) S ⧸ J) (σ c) *
        μ.prod fun x n => Ideal.Quotient.mk J (MvPolynomial.X (g x)) ^ n) ^ p = _
      rw [e0]
      refine Finsupp.sum_congr fun μ _ => ?_
      congr 1
      refine Finsupp.prod_congr fun x _ => ?_
      rw [hz, ← hσg]
    have h2 : residue _ (hh j) ^ p = residue _ (Ideal.Quotient.mk J (MvPolynomial.X j)) ^ p := by
      rw [← map_pow, ← map_pow, h1, hz]
      exact (hθ (b j)).symm
    have h3 : (residue _ (hh j) - residue _ (Ideal.Quotient.mk J (MvPolynomial.X j))) ^ p = 0 := by
      rw [sub_pow_char, h2, sub_self]
    exact sub_eq_zero.mp ((pow_eq_zero_iff hp.ne_zero).mp h3)
  let yy : {j // j ∉ Set.range g} → MvPolynomial (Fin s) S ⧸ J := fun j =>
    Ideal.Quotient.mk J (MvPolynomial.X j) - hh j
  have hyy : ∀ j, yy j ∈ maximalIdeal (MvPolynomial (Fin s) S ⧸ J) := fun j =>
    (residue_eq_zero_iff _).mp (by rw [RingHom.map_sub, hhres, sub_self])
  have hkill : ∀ (E : (MvPolynomial (Fin s) S ⧸ J) →+ ResidueField (MvPolynomial (Fin s) S ⧸ J))
      (hE : ∀ x y, E (x * y) = residue _ x * E y + residue _ y * E x),
      (∀ c, E (Ideal.Quotient.mk J (MvPolynomial.C (σ c))) = 0) →
      (∀ x : B, E (Ideal.Quotient.mk J (MvPolynomial.X (g x))) = 0) → ∀ l, E (hh l) = 0 := by
    intro E hE h1 h2 l
    exact (dualDerivations_mem_kerSubring _ E hE).mp (dualDerivations_sum_mem _
      (fun c => algebraMap S (MvPolynomial (Fin s) S ⧸ J) (σ c))
      (fun x : B => Ideal.Quotient.mk J (MvPolynomial.X (g x))) (a l)
      (fun c => (dualDerivations_mem_kerSubring _ E hE).mpr (h1 c))
      (fun μ _ x _ => (dualDerivations_mem_kerSubring _ E hE).mpr (h2 x)))
  have hEφ : ∀ i, ∃ E : (MvPolynomial (Fin s) S ⧸ J) →+ ResidueField (MvPolynomial (Fin s) S ⧸ J),
      (∀ x y, E (x * y) = residue _ x * E y + residue _ y * E x) ∧
      (∀ (x : S) (hx : x ∈ maximalIdeal S), E (Ideal.Quotient.mk J (MvPolynomial.C x)) =
        θ (σ (φ i ((maximalIdeal S).toCotangent ⟨x, hx⟩)))) ∧
      (∀ c, E (Ideal.Quotient.mk J (MvPolynomial.C (σ c))) = 0) ∧
      (∀ l, E (Ideal.Quotient.mk J (MvPolynomial.X l)) = 0) := by
    intro i
    obtain ⟨D, hDl, hDσ, hDm⟩ := dualDerivations_cotangentForm σ hσ (φ i)
    have hDall : ∀ x, D x = φ i ((maximalIdeal S).toCotangent
        ⟨x - σ (residue S x), dualDerivations_sub_mem σ hσ x⟩) := by
      intro x
      rw [← hDm _ (dualDerivations_sub_mem σ hσ x), map_sub, hDσ, sub_zero]
    let d : S →+ ResidueField (MvPolynomial (Fin s) S ⧸ J) :=
      ((θ.comp σ).toAddMonoidHom).comp D
    have hd : ∀ x y, d (x * y) = θ x * d y + θ y * d x := by
      intro x y
      show θ (σ (D (x * y))) = θ x * θ (σ (D y)) + θ y * θ (σ (D x))
      rw [hDl, map_add, map_add, map_mul, map_mul, map_mul, map_mul, ← hθ x, ← hθ y]
    have hdb : ∀ l, d (b l) = 0 := by
      intro l
      show θ (σ (D (b l))) = 0
      rw [hDall]
      by_cases hl : l ∈ Set.range g
      · obtain ⟨x, rfl⟩ := hl
        have h0 : (⟨b (g x) - σ (residue S (b (g x))), dualDerivations_sub_mem σ hσ _⟩ :
            maximalIdeal S) = 0 := by
          ext1
          simp [hg, hσg]
        rw [h0, map_zero, map_zero, map_zero, map_zero]
      · rw [hφW i _ (Submodule.subset_span ⟨⟨l, hl⟩, rfl⟩), map_zero, map_zero]
    obtain ⟨E, hEl, hEC, hEX⟩ := dualDerivations_exists_quotient (p := p) b J hJ
      (dualDerivations_sqz θ d hd) (fun x => dualDerivations_sqz_fst _ _ _ x)
      (fun l => by rw [dualDerivations_sqz_snd, hdb]) 0 hp0
    refine ⟨E, hEl, fun x hx => ?_, fun c => ?_, fun l => ?_⟩
    · rw [hEC, dualDerivations_sqz_snd]
      show θ (σ (D x)) = _
      rw [hDm x hx]
    · rw [hEC, dualDerivations_sqz_snd]
      show θ (σ (D (σ c))) = 0
      rw [hDσ, map_zero, map_zero]
    · rw [hEX]
      rfl
  have hF : ∀ j : {j // j ∉ Set.range g}, ∃ E : (MvPolynomial (Fin s) S ⧸ J) →+
      ResidueField (MvPolynomial (Fin s) S ⧸ J),
      (∀ x y, E (x * y) = residue _ x * E y + residue _ y * E x) ∧
      (∀ x, E (Ideal.Quotient.mk J (MvPolynomial.C x)) = 0) ∧
      (∀ l, E (Ideal.Quotient.mk J (MvPolynomial.X l)) = if l = (j : Fin s) then 1 else 0) := by
    intro j
    obtain ⟨E, hEl, hEC, hEX⟩ := dualDerivations_exists_quotient (p := p) b J hJ
      (dualDerivations_sqz θ 0 (fun x y => by simp)) (fun x => dualDerivations_sqz_fst _ _ _ x)
      (fun l => by rw [dualDerivations_sqz_snd]; rfl) (fun l => if l = (j : Fin s) then 1 else 0) hp0
    refine ⟨E, hEl, fun x => ?_, fun l => ?_⟩
    · rw [hEC, dualDerivations_sqz_snd]
      rfl
    · rw [hEX]
  choose Eφ hEφl hEφm hEφσ hEφX using hEφ
  choose F hFl hFC hFX using hF
  let w : Fin (Module.finrank (ResidueField S) C') ⊕ {j // j ∉ Set.range g} →
      MvPolynomial (Fin s) S ⧸ J := Sum.elim (fun i => algebraMap S _ (xs i : S)) yy
  have hw : ∀ t, w t ∈ maximalIdeal (MvPolynomial (Fin s) S ⧸ J) := by
    rintro (i | j)
    · exact hmR _ (xs i).2
    · exact hyy j
  let E : Fin (Module.finrank (ResidueField S) C') ⊕ {j // j ∉ Set.range g} →
      (MvPolynomial (Fin s) S ⧸ J) →+ ResidueField (MvPolynomial (Fin s) S ⧸ J) := Sum.elim Eφ F
  have hE : ∀ t x y, E t (x * y) = residue _ x * E t y + residue _ y * E t x := by
    rintro (i | j)
    · exact hEφl i
    · exact hFl j
  have hFh : ∀ j l, F j (hh l) = 0 := fun j l => hkill (F j) (hFl j) (fun c => hFC j _)
    (fun x => by rw [hFX, if_neg]; intro hx; exact j.2 ⟨x, hx⟩) l
  have hEφh : ∀ i l, Eφ i (hh l) = 0 := fun i l => hkill (Eφ i) (hEφl i) (hEφσ i)
    (fun x => hEφX i _) l
  have hEx : ∀ t t', E t (w t') = if t' = t then 1 else 0 := by
    rintro (i | j) (i' | j')
    · show Eφ i (Ideal.Quotient.mk J (MvPolynomial.C (xs i' : S))) = _
      rw [hEφm i _ (xs i').2]
      have hx : (⟨(xs i' : S), (xs i').2⟩ : maximalIdeal S) = xs i' := rfl
      rw [hx, hxs, hφC]
      by_cases hii : i' = i
      · rw [if_pos hii, if_pos (by rw [hii]), map_one, map_one]
      · rw [if_neg hii, if_neg (fun h => hii (Sum.inl_injective h)), map_zero, map_zero]
    · show Eφ i (Ideal.Quotient.mk J (MvPolynomial.X (j' : Fin s)) - hh j') = _
      rw [map_sub, hEφX, hEφh, sub_zero, if_neg Sum.inr_ne_inl]
    · show F j (Ideal.Quotient.mk J (MvPolynomial.C (xs i' : S))) = _
      rw [hFC, if_neg Sum.inl_ne_inr]
    · show F j (Ideal.Quotient.mk J (MvPolynomial.X (j' : Fin s)) - hh j') = _
      rw [map_sub, hFX, hFh, sub_zero]
      by_cases hjj : j' = j
      · rw [if_pos (by rw [hjj]), if_pos (by rw [hjj])]
      · rw [if_neg (fun h => hjj (Subtype.ext h)), if_neg (fun h => hjj (Sum.inr_injective h))]
  have hli' := dualDerivations_linearIndependent w hw E hE hEx
  have hcard : Module.finrank (ResidueField S) C' + Fintype.card {j // j ∉ Set.range g} ≤
      Module.finrank (ResidueField (MvPolynomial (Fin s) S ⧸ J))
        (CotangentSpace (MvPolynomial (Fin s) S ⧸ J)) := by
    have h := hli'.fintype_card_le_finrank
    rw [Fintype.card_sum, Fintype.card_fin] at h
    exact h
  have hsum := Submodule.finrank_add_eq_of_isCompl hC'
  have hWle : Module.finrank (ResidueField S) W ≤ Fintype.card {j // j ∉ Set.range g} :=
    finrank_range_le_card v
  rw [linearIndependent_iff_card_eq_finrank_span]
  show Fintype.card {j // j ∉ Set.range g} = Module.finrank (ResidueField S) W
  omega

end

theorem dualDerivations_residue {p : ℕ} [Fact p.Prime] {S : Type u} [CommRing S]
    [IsRegularLocalRing S] [CharP S p] [IsAdicComplete (maximalIdeal S) S] {s : ℕ} (b : Fin s → S)
    [IsRegularLocalRing (MvPolynomial (Fin s) S ⧸
      Ideal.span (Set.range fun i => MvPolynomial.X i ^ p - MvPolynomial.C (b i)))] :
    ∃ D : Fin s → Derivation ℤ S (ResidueField S),
      ∀ i j, D i (b j) = if j = i then 1 else 0 := by
  classical
  have : CharP (ResidueField S) p := dualDerivations_charP_residueField
  obtain ⟨B, g, σ, δ, hg, hBc, hσ, hσg, hδ, -⟩ := dualDerivations_setup (p := p) b
  have hli := dualDerivations_independent_of_regular b _ rfl B g σ hg hBc hσ hσg
  obtain ⟨d, hd⟩ := dualDerivations_of_independent b B g σ δ hg hσ hσg hδ hli
  refine ⟨fun i => (Algebra.linearMap S (ResidueField S)).compDer (d i), fun i j => ?_⟩
  show Algebra.linearMap S (ResidueField S) (d i (b j)) = _
  rw [hd, Algebra.linearMap_apply]
  split_ifs <;> simp

theorem dualDerivations_complete {p : ℕ} [Fact p.Prime] {S : Type u} [CommRing S]
    [IsRegularLocalRing S] [CharP S p] [IsAdicComplete (maximalIdeal S) S] {ι : Type u}
    [DecidableEq ι] (b : ι → S)
    (h : ∀ T : Finset ι, ∃ D : T → Derivation ℤ S (ResidueField S),
      ∀ i j : T, D i (b j) = if j = i then 1 else 0) :
    ∃ d : ι → Derivation ℤ S S, ∀ i j, d i (b j) = if j = i then 1 else 0 := by
  classical
  have : CharP (ResidueField S) p := dualDerivations_charP_residueField
  obtain ⟨B, g, σ, δ, hg, hBc, hσ, hσg, hδ, -⟩ := dualDerivations_setup (p := p) b
  have hli : LinearIndependent (ResidueField S) (fun j : {j // j ∉ Set.range g} =>
      (maximalIdeal S).toCotangent ⟨b j - σ (residue S (b j)), dualDerivations_sub_mem σ hσ _⟩) := by
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    choose a ha using fun j : {j // j ∉ Set.range g} => hBc j
    let T : Finset ι := s.image Subtype.val ∪
      s.biUnion fun j => ((a j).support.biUnion fun μ => μ.support).image g
    obtain ⟨D, hD⟩ := h T
    have hsT : ∀ j ∈ s, (j : ι) ∈ T := fun j hj =>
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj)
    let E : s → S →+ ResidueField S := fun i => (D ⟨i, hsT i i.2⟩).toLinearMap.toAddMonoidHom
    have hE : ∀ i x y, E i (x * y) = residue S x * E i y + residue S y * E i x := by
      intro i x y
      show D _ (x * y) = residue S x * D _ y + residue S y * D _ x
      rw [Derivation.leibniz, Algebra.smul_def, Algebra.smul_def,
        IsLocalRing.ResidueField.algebraMap_eq]
    have hEx : ∀ i j : s, E i (b j - σ (residue S (b j))) = if j = i then 1 else 0 := by
      intro i j
      have hσ0 : E i (σ (residue S (b j))) = 0 := by
        rw [← (ha j).2, dualDerivations_map_combination]
        refine (dualDerivations_mem_kerSubring (residue S) (E i) (hE i)).mp
          (dualDerivations_sum_mem _ (fun e => σ (e ^ p)) (fun x : B => σ (x : ResidueField S)) _
            (fun e => ?_) (fun μ hμ x hx => ?_))
        · rw [dualDerivations_mem_kerSubring, map_pow]
          show D _ (σ e ^ p) = 0
          rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
        · rw [dualDerivations_mem_kerSubring, hσg]
          have hxT : g x ∈ T := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨j, j.2, Finset.mem_image_of_mem g (Finset.mem_biUnion.mpr ⟨μ, hμ, hx⟩)⟩)
          show D _ (b ((⟨g x, hxT⟩ : T) : ι)) = 0
          rw [hD, if_neg]
          intro hgi
          exact i.1.2 ⟨x, congrArg Subtype.val hgi⟩
      rw [map_sub, hσ0, sub_zero]
      show D _ (b ((⟨j, hsT j j.2⟩ : T) : ι)) = _
      rw [hD]
      by_cases hji : j = i
      · rw [if_pos (by rw [hji]), if_pos hji]
      · rw [if_neg, if_neg hji]
        intro h'
        exact hji (Subtype.ext (Subtype.ext (congrArg (fun t : T => (t : ι)) h')))
    exact dualDerivations_linearIndependent (R := S) (fun i : s => b i - σ (residue S (b i)))
      (fun i => dualDerivations_sub_mem σ hσ _) E hE hEx
  have : Finite {j // j ∉ Set.range g} := hli.finite
  exact dualDerivations_of_independent b B g σ δ hg hσ hσg hδ hli

end Excellent

end LargeCharacteristic

end
