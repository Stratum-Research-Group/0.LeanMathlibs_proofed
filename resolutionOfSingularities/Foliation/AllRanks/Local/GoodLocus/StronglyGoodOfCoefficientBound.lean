import Mathlib
import Foliation.AllRanks.Local.GoodLocus.NonStronglyGoodDerivation
import Foliation.AllRanks.Local.GoodLocus.DerivationExtensionLocalization
import Foliation.Curves.GaloisCharts.DerivationRaisingDivisorialValuation
import Foliation.Statement.ProjectiveLineModel

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts Foliation.Statement CompleteModels

universe u

section WT

theorem pos_of_nonneg_neg_one_add {x : WithTop ℤ} (h : 0 ≤ ((-1 : ℤ) : WithTop ℤ) + x) : 0 < x := by
  induction x using WithTop.recTopCoe with
  | top => exact WithTop.coe_lt_top 0
  | coe n =>
    have h' : (0 : ℤ) ≤ -1 + n := by exact_mod_cast h
    exact_mod_cast (show (0 : ℤ) < n by omega)

theorem le_neg_one_add_of_lt {x y : WithTop ℤ} (hx : x ≠ ⊤) (h : x < y) : x ≤ ((-1 : ℤ) : WithTop ℤ) + y := by
  induction x using WithTop.recTopCoe with
  | top => exact absurd rfl hx
  | coe m =>
    induction y using WithTop.recTopCoe with
    | top => simp
    | coe n =>
      have h' : m < n := by exact_mod_cast h
      exact_mod_cast (show m ≤ -1 + n by omega)

end WT

theorem coe_finset_sum_derivation_apply {k T : Type*} [Field k] [CommRing T] [Algebra k T] {ι : Type*} (s : Finset ι)
    (D : ι → Derivation k T T) (x : T) : (∑ i ∈ s, D i) x = ∑ i ∈ s, D i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

section Glob

variable {k B L : Type*} [Field k] [CommRing B] [IsDomain B] [Algebra k B] [Field L] [Algebra B L]
  [IsFractionRing B L] [Algebra k L] [IsScalarTower k B L]

variable (L) in

noncomputable def localizationToFractionField (p : Ideal B) [p.IsPrime] : Localization.AtPrime p →+* L :=
  IsLocalization.lift (M := p.primeCompl) (g := algebraMap B L) fun y =>
    isUnit_iff_ne_zero.2 fun h => y.2 (by
      rw [(map_eq_zero_iff _ (IsFractionRing.injective B L)).1 h]; exact p.zero_mem)

theorem localizationToFractionField_algebraMap (p : Ideal B) [p.IsPrime] (b : B) :
    localizationToFractionField L p (algebraMap B (Localization.AtPrime p) b) = algebraMap B L b :=
  IsLocalization.lift_eq _ _

theorem algebraMap_primeCompl_ne_zero_fractionField (p : Ideal B) [p.IsPrime] (s : p.primeCompl) : algebraMap B L (s : B) ≠ 0 := fun h =>
  s.2 (by rw [(map_eq_zero_iff _ (IsFractionRing.injective B L)).1 h]; exact p.zero_mem)

theorem localizationToFractionField_mk' (p : Ideal B) [p.IsPrime] (b : B) (s : p.primeCompl) :
    localizationToFractionField L p (IsLocalization.mk' (Localization.AtPrime p) b s) = algebraMap B L b / algebraMap B L s := by
  rw [eq_div_iff (algebraMap_primeCompl_ne_zero_fractionField p s), ← localizationToFractionField_algebraMap p, ← localizationToFractionField_algebraMap p, ← map_mul, IsLocalization.mk'_spec]

theorem localizationToFractionField_injective (p : Ideal B) [p.IsPrime] : Function.Injective (localizationToFractionField L p) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
  show IsLocalization.mk' (Localization.AtPrime p) b s = 0
  simp only [localizationToFractionField_mk', div_eq_zero_iff, algebraMap_primeCompl_ne_zero_fractionField p s, or_false] at hx
  rw [(map_eq_zero_iff _ (IsFractionRing.injective B L)).1 hx, IsLocalization.mk'_zero]

theorem isExtensionOf_comp_localizationToFractionField (p : Ideal B) [p.IsPrime] {Z : Derivation k B B} {δ : Derivation k L L}
    {Z' : Derivation k (Localization.AtPrime p) (Localization.AtPrime p)} (hδ : IsExtensionOf δ Z) (hZ' : IsExtensionOf Z' Z) :
    ∀ x, δ (localizationToFractionField L p x) = localizationToFractionField L p (Z' x) := by
  intro x
  obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
  set y := IsLocalization.mk' (Localization.AtPrime p) b t
  have e1 : y * algebraMap B (Localization.AtPrime p) t = algebraMap B (Localization.AtPrime p) b :=
    IsLocalization.mk'_spec _ b t
  have h1 := congrArg (fun z => δ (localizationToFractionField L p z)) e1
  have h2 := congrArg (fun z => localizationToFractionField L p (Z' z)) e1
  simp only [map_mul, Derivation.leibniz, smul_eq_mul, localizationToFractionField_algebraMap, hδ _, hZ' _, map_add] at h1 h2
  have hne := algebraMap_primeCompl_ne_zero_fractionField (L := L) p t
  apply mul_left_cancel₀ hne
  linear_combination h1 - h2

theorem linearIndependent_extensions_of_basis {TT : Submodule B (Derivation k B B)} {ι : Type*} [Fintype ι] (bs : Module.Basis ι B TT)
    {E : ι → Derivation k L L} (hE : ∀ j, IsExtensionOf (E j) (bs j : Derivation k B B)) (c : ι → L)
    (hc : ∑ j, c j • E j = 0) : ∀ j, c j = 0 := by
  classical
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors B) Finset.univ c
  choose w hw using fun j => hd j (Finset.mem_univ j)
  have h1 : ∑ j, w j • (bs j : Derivation k B B) = 0 := by
    ext b
    apply IsFractionRing.injective B L
    have := congrArg (fun θ : Derivation k L L => algebraMap B L (d : B) * θ (algebraMap B L b)) hc
    simp only [coe_finset_sum_derivation_apply, Derivation.smul_apply, smul_eq_mul, hE _ b, Derivation.zero_apply, mul_zero,
      Finset.mul_sum] at this
    rw [coe_finset_sum_derivation_apply, Derivation.zero_apply, map_zero, map_sum, ← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.smul_apply, smul_eq_mul, map_mul, hw j, Algebra.smul_def]
    ring
  have h2 : ∑ j, w j • bs j = 0 := Subtype.ext (by simpa using h1)
  have h3 := Fintype.linearIndependent_iff.1 bs.linearIndependent w h2
  intro j
  have h4 := hw j
  rw [h3 j, map_zero, Algebra.smul_def] at h4
  have hd0 : algebraMap B L (d : B) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
  exact (mul_eq_zero.1 h4.symm).resolve_left hd0

theorem not_inValuationRingSpan_uniformizer_smul (p : Ideal B) [p.IsPrime] (TT : Submodule B (Derivation k B B)) [Module.Free B TT]
    [Module.Finite B TT] (μ : AddValuation L (WithTop ℤ)) (hcent : IsCentredAt μ p) {t : L}
    (ht : μ t = ((-1 : ℤ) : WithTop ℤ)) {Z : Derivation k B B} (hZ : Z ∈ TT) {δ : Derivation k L L}
    (hδ : IsExtensionOf δ Z) {Z' : Derivation k (Localization.AtPrime p) (Localization.AtPrime p)} (hZ' : IsExtensionOf Z' Z)
    (hZ'not : Z' ∉ maximalIdeal (Localization.AtPrime p) • localizeDerivationModule TT p) : ¬ InValuationRingSpan μ TT (t • δ) := by
  classical
  haveI : Algebra.FormallyEtale B L := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors B)
  rintro ⟨n, a, D, ha, hD, hθ⟩
  let bs := Module.Free.chooseBasis B TT
  let e : Module.Free.ChooseBasisIndex B TT → Derivation k B B := fun j => (bs j : Derivation k B B)
  choose EL hEL using fun θ : Derivation k B B => exists_isExtensionOf (k := k) (T := L) θ
  choose EO hEO using fun θ : Derivation k B B => exists_isExtensionOf (k := k) (T := Localization.AtPrime p) θ
  have hrep : ∀ θ (hθ : θ ∈ TT), θ = ∑ j, (bs.repr ⟨θ, hθ⟩ j) • e j := by
    intro θ hθ
    have := congrArg Subtype.val (bs.sum_repr ⟨θ, hθ⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    exact this.symm
  choose δi hδiTT hδiext using hD
  let r : Fin n → Module.Free.ChooseBasisIndex B TT → B := fun i j => bs.repr ⟨δi i, hδiTT i⟩ j
  let z := bs.repr ⟨Z, hZ⟩
  have hDrep : ∀ i, D i = ∑ j, algebraMap B L (r i j) • EL (e j) := fun i =>
    isExtensionOf_unique (hδiext i) (by
      rw [hrep (δi i) (hδiTT i)]
      exact IsExtensionOf.sum _ fun j => (hEL (e j)).smul _)
  have hδrep : δ = ∑ j, algebraMap B L (z j) • EL (e j) :=
    isExtensionOf_unique hδ (by
      rw [hrep Z hZ]
      exact IsExtensionOf.sum _ fun j => (hEL (e j)).smul _)
  have hZ'rep : Z' = ∑ j, algebraMap B (Localization.AtPrime p) (z j) • EO (e j) :=
    isExtensionOf_unique hZ' (by
      rw [hrep Z hZ]
      exact IsExtensionOf.sum _ fun j => (hEO (e j)).smul _)
  have eA : ∑ j, (t * algebraMap B L (z j)) • EL (e j) = t • δ := by
    rw [hδrep, Finset.smul_sum]
    simp_rw [smul_smul]
  have eB : ∑ j, (∑ i, a i * algebraMap B L (r i j)) • EL (e j) = ∑ i, a i • D i := by
    simp_rw [hDrep, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have hsum : ∑ j, (t * algebraMap B L (z j) - ∑ i, a i * algebraMap B L (r i j)) • EL (e j) = 0 := by
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib, eA, eB, hθ, sub_self]
  have hind := linearIndependent_extensions_of_basis (L := L) bs (E := fun j => EL (e j)) (fun j => hEL (e j)) _ hsum
  have hz : ∀ j, z j ∈ p := by
    intro j
    have h1 := sub_eq_zero.1 (hind j)
    have h2 : (0 : WithTop ℤ) ≤ μ (∑ i, a i * algebraMap B L (r i j)) :=
      AddValuation.map_le_sum μ fun i _ => by
        rw [AddValuation.map_mul]
        exact add_nonneg (ha i) (hcent _).1
    rw [← h1, AddValuation.map_mul, ht] at h2
    exact ((hcent (z j)).2).1 (pos_of_nonneg_neg_one_add h2)
  apply hZ'not
  rw [hZ'rep]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul ?_ (mem_localizeDerivationModule_of_isExtensionOf TT (bs j).2 (hEO (e j)))
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p) p _).2 (hz j)

end Glob

theorem isStronglyGood_closedPoint_of_preservingDerivationsInValuationSpan_of_notGoodDerivationHasIncreasingDivisorialValuation (h12 : Curves.GaloisCharts.NotGoodDerivationHasIncreasingDivisorialValuation.{u}) : ValuationSpanImpliesStronglyGood.{u} := by
  intro k _ _ _ B _ _ _ _ L _ _ _ _ _ p _ hreg TT hfree hfin hinv hL
  by_contra hns
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  haveI : IsNoetherianRing (Localization.AtPrime p) :=
    IsLocalization.isNoetherianRing p.primeCompl _ inferInstance
  haveI := hreg
  haveI : Algebra.FormallyEtale B L := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors B)

  obtain ⟨X2, hX2TT, hX2not, hX2m, N, hN⟩ := exists_derivation_not_mem_smul_of_not_isStronglyGood (k := k) (residue_algebraMap_surjective_of_isMaximal (k := k) inferInstance)
    (localizeDerivationModule TT p) (localizeDerivationModule_fg TT hfin) (isInvolutive_localizeDerivationModule TT hinv) hns

  obtain ⟨s, Z, hZTT, hZext⟩ := exists_primeCompl_smul_isExtensionOf_of_mem_localizeDerivationModule p TT hX2TT
  set Z2 := algebraMap B (Localization.AtPrime p) (s : B) • X2 with hZ2def
  have hsunit : IsUnit (algebraMap B (Localization.AtPrime p) (s : B)) := IsLocalization.map_units _ s
  have hZ2not : Z2 ∉ maximalIdeal (Localization.AtPrime p) • localizeDerivationModule TT p := fun h => hX2not (by
    have := Submodule.smul_mem _ (↑hsunit.unit⁻¹ : Localization.AtPrime p) h
    rwa [hZ2def, smul_smul, hsunit.val_inv_mul, one_smul] at this)
  have hZ2m : ∀ f, Z2 f ∈ maximalIdeal (Localization.AtPrime p) := fun f => by
    rw [hZ2def, Derivation.smul_apply, smul_eq_mul]; exact Ideal.mul_mem_left _ _ (hX2m f)
  have hZ2N := iterate_smul_mem_sq_of_iterate_mem_sq hX2m (algebraMap B (Localization.AtPrime p) (s : B)) hN
  have hZ20 : Z2 ≠ 0 := fun h => hZ2not (h ▸ Submodule.zero_mem _)

  obtain ⟨δ, hδ⟩ := exists_isExtensionOf (k := k) (T := L) Z
  have hδψ := isExtensionOf_comp_localizationToFractionField (L := L) p hδ hZext

  let f := IsScalarTower.toAlgHom k B L
  have hfinj : Function.Injective f := IsFractionRing.injective B L
  let A : Subalgebra k L := f.range
  let φ : B ≃ₐ[k] A := AlgEquiv.ofInjective f hfinj
  have hφ : ∀ b, ((φ b : A) : L) = algebraMap B L b := fun b => rfl
  have hφs : ∀ a : A, (a : L) = algebraMap B L (φ.symm a) := fun a => by
    rw [← hφ, AlgEquiv.apply_symm_apply]
  let P : Ideal A := p.comap φ.symm
  haveI hPmax : P.IsMaximal := Ideal.comap_isMaximal_of_surjective φ.symm φ.symm.surjective
  haveI : P.IsPrime := hPmax.isPrime
  let O : Subalgebra k L := localizationSubalgebra k A P
  have memO : ∀ z : L, z ∈ O ↔ ∃ x, localizationToFractionField L p x = z := by
    intro z
    change z ∈ localizationSet k A P ↔ _
    constructor
    · rintro ⟨a, b, hb, rfl⟩
      have hb' : φ.symm b ∈ p.primeCompl := hb
      refine ⟨IsLocalization.mk' (Localization.AtPrime p) (φ.symm a) ⟨φ.symm b, hb'⟩, ?_⟩
      rw [localizationToFractionField_mk', hφs a, hφs b]
    · rintro ⟨x, rfl⟩
      obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
      refine ⟨φ b, φ t, ?_, ?_⟩
      · change φ.symm (φ t) ∉ p
        rw [AlgEquiv.symm_apply_apply]; exact t.2
      · rw [localizationToFractionField_mk', hφ, hφ]
  have nonunit : ∀ x, IsNonunitIn (O : Set L) (localizationToFractionField L p x) ↔ x ∈ maximalIdeal (Localization.AtPrime p) := by
    intro x
    constructor
    · intro h
      by_contra hx
      have hu : IsUnit x := by
        by_contra hu; exact hx ((mem_maximalIdeal x).2 hu)
      rcases h with h0 | hinv
      · exact (hu.map (localizationToFractionField L p)).ne_zero h0
      · apply hinv
        rw [SetLike.mem_coe, memO]
        refine ⟨↑hu.unit⁻¹, ?_⟩
        rw [← mul_eq_one_iff_eq_inv₀ (hu.map (localizationToFractionField L p)).ne_zero, ← map_mul, hu.val_inv_mul, map_one]
    · intro hx
      by_cases h0 : localizationToFractionField L p x = 0
      · exact Or.inl h0
      · refine Or.inr fun hinv => ?_
        obtain ⟨y, hy⟩ := (memO _).1 hinv
        have : localizationToFractionField L p (x * y) = localizationToFractionField L p 1 := by rw [map_mul, hy, mul_inv_cancel₀ h0, map_one]
        exact (mem_maximalIdeal x).1 hx (isUnit_iff_exists_inv.2 ⟨y, localizationToFractionField_injective p this⟩)
  let ψO : Localization.AtPrime p →+* O := (localizationToFractionField L p).codRestrict O fun x => (memO _).2 ⟨x, rfl⟩
  have hψO : ∀ x, ((ψO x : O) : L) = localizationToFractionField L p x := fun x => rfl
  have hψObij : Function.Bijective ψO := by
    refine ⟨fun x y h => localizationToFractionField_injective p (by rw [← hψO, ← hψO, h]), fun z => ?_⟩
    obtain ⟨x, hx⟩ := (memO z).1 z.2
    exact ⟨x, Subtype.ext hx⟩
  let eO : Localization.AtPrime p ≃+* O := RingEquiv.ofBijective ψO hψObij
  have hregO : IsRegularLocalRing O := IsRegularLocalRing.of_ringEquiv eO
  have hmapm : Ideal.map eO (maximalIdeal (Localization.AtPrime p)) ≤ maximalIdealOf k O := by
    rw [Ideal.map_le_iff_le_comap]
    intro w hw
    exact Ideal.subset_span ((nonunit w).2 hw)
  have msq : ∀ y ∈ maximalIdeal (Localization.AtPrime p) ^ 2,
      localizationToFractionField L p y ∈ ((↑) : O → L) '' ((maximalIdealOf k O ^ 2 : Ideal O) : Set O) := by
    intro y hy
    refine ⟨eO y, ?_, rfl⟩
    have h1 : eO y ∈ Ideal.map eO (maximalIdeal (Localization.AtPrime p) ^ 2) := Ideal.mem_map_of_mem _ hy
    rw [Ideal.map_pow, sq] at h1
    rw [SetLike.mem_coe, sq]
    exact Ideal.mul_mono hmapm hmapm h1

  have hδO : ∀ a ∈ O, δ a ∈ O := by
    intro a ha
    obtain ⟨x, rfl⟩ := (memO a).1 ha
    rw [hδψ]; exact (memO _).2 ⟨_, rfl⟩
  have hδ0 : δ ≠ 0 := by
    intro h
    apply hZ20
    ext x
    apply localizationToFractionField_injective (L := L) p
    rw [← hδψ, h, Derivation.zero_apply, Derivation.zero_apply, map_zero]
  have hsemi : Function.Semiconj (localizationToFractionField L p) Z2 δ := fun x => (hδψ x).symm
  have hng : ¬ IsLogCanonicalAt k O δ := by
    rintro (⟨s0, hs0, hns0⟩ | hall)
    · obtain ⟨x, rfl⟩ := (memO _).1 hs0
      rw [hδψ] at hns0
      exact hns0 ((nonunit _).2 (hZ2m x))
    · obtain ⟨z, hz, hnz, hnot⟩ := hall N
      obtain ⟨x, rfl⟩ := (memO _).1 hz
      have hxm := (nonunit x).1 hnz
      apply hnot
      rw [← hsemi.iterate_right N x]
      exact msq _ (hZ2N x hxm)

  have hAfg : A.FG := by
    have := Subalgebra.FG.map f (Algebra.FiniteType.out (R := k) (A := B))
    rwa [Algebra.map_top] at this
  have hAfrac : ∀ x : L, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b := by
    intro x
    obtain ⟨a0, b0, hb0, rfl⟩ := IsFractionRing.div_surjective B x
    exact ⟨algebraMap B L a0, ⟨a0, rfl⟩, algebraMap B L b0, ⟨b0, rfl⟩,
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb0, rfl⟩

  obtain ⟨μ, hμdiv, hμdom, hμ⟩ := h12 k L A hAfg hAfrac P hPmax O rfl hregO δ hδ0 hδO hng
  have hcent : IsCentredAt μ p := by
    intro b
    have hbO : algebraMap B L b ∈ O := (memO _).2 ⟨algebraMap B _ b, localizationToFractionField_algebraMap p b⟩
    obtain ⟨h1, h2⟩ := hμdom _ hbO
    refine ⟨h1, ?_⟩
    rw [h2, ← localizationToFractionField_algebraMap p b, nonunit]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p) p _

  obtain ⟨t, ht⟩ := hμdiv.2.1 (-1)
  apply not_inValuationRingSpan_uniformizer_smul (L := L) p TT μ hcent ht hZTT hδ hZext hZ2not
  apply hL μ hμdiv hcent
  · exact Submodule.smul_mem _ t (Submodule.subset_span ⟨Z, hZTT, hδ⟩)
  · intro g
    rw [Derivation.smul_apply, smul_eq_mul, AddValuation.map_mul, ht]
    by_cases hg : g = 0
    · subst hg; simp
    · exact le_neg_one_add_of_lt ((AddValuation.top_iff μ).not.2 hg) (hμ g hg)

theorem isStronglyGood_closedPoint_of_preservingDerivationsInValuationSpan : ValuationSpanImpliesStronglyGood.{u} := isStronglyGood_closedPoint_of_preservingDerivationsInValuationSpan_of_notGoodDerivationHasIncreasingDivisorialValuation Curves.GaloisCharts.notGoodDerivationHasIncreasingDivisorialValuation

end Foliation.AllRanks.Local.GoodLocus

namespace Foliation.AllRanks.Local.GoodLocus

universe u

theorem isStronglyGood_localizeDerivationModule_closedPoint_of_preservingDerivationsInValuationSpan : ValuationSpanImpliesStronglyGood.{u} := isStronglyGood_closedPoint_of_preservingDerivationsInValuationSpan

end Foliation.AllRanks.Local.GoodLocus
