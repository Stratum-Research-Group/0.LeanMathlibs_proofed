import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.Excellent.CompletionFacts
import LargeCharacteristic.Foundations.FiniteAlgebraProduct

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic

namespace Excellent

private lemma gRingPolynomialReduction_regular_comap {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (Y : Ideal S) [Y.IsPrime]
    (h : IsRegularLocalRing (Localization.AtPrime (Y.comap e))) :
    IsRegularLocalRing (Localization.AtPrime Y) := by
  have hM : (Y.comap e).primeCompl.map e.toMonoidHom = Y.primeCompl := by
    ext s
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact hr
    · intro hs
      refine ⟨e.symm s, ?_, by simp⟩
      show e.symm s ∉ Y.comap e
      rw [Ideal.mem_comap, RingEquiv.apply_symm_apply]
      exact hs
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (Y.comap e))
      (Localization.AtPrime Y) e hM)

private lemma gRingPolynomialReduction_isRegularRing_of_isLocalization {E T : Type*} [CommRing E]
    [CommRing T] [Algebra E T] [IsNoetherianRing E] (M : Submonoid E) [IsLocalization M T]
    (h : ∀ (Y : Ideal E) [Y.IsPrime], Disjoint (M : Set E) (Y : Set E) →
      IsRegularLocalRing (Localization.AtPrime Y)) : IsRegularRing T := by
  have : IsNoetherianRing T := IsLocalization.isNoetherianRing M T inferInstance
  rw [isRegularRing_iff]
  intro Y' _
  obtain ⟨_, hd⟩ := (IsLocalization.isPrime_iff_isPrime_disjoint (M := M) (S := T) Y').mp ‹_›
  have hreg := h (Y'.comap (algebraMap E T)) hd
  have : IsLocalization.AtPrime (Localization.AtPrime Y') (Y'.comap (algebraMap E T)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (M := M) (p := Y') _
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv
    (Y'.comap (algebraMap E T)).primeCompl (Localization.AtPrime (Y'.comap (algebraMap E T)))
    (Localization.AtPrime Y')).toRingEquiv

set_option maxHeartbeats 1000000 in

private lemma gRingPolynomialReduction_regular_core {O B : Type*} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] [CommRing B] [Algebra O B] [Module.Finite O B]
    (HB : ∀ (n₀ : Ideal B) [n₀.IsPrime]
      (y : Ideal (AdicCompletion (maximalIdeal (Localization.AtPrime n₀)) (Localization.AtPrime n₀)))
      [y.IsPrime], y.comap (algebraMap (Localization.AtPrime n₀)
        (AdicCompletion (maximalIdeal (Localization.AtPrime n₀)) (Localization.AtPrime n₀))) = ⊥ →
        IsRegularLocalRing (Localization.AtPrime y))
    (Y : Ideal (TensorProduct O (AdicCompletion (maximalIdeal O) O) B)) [Y.IsPrime]
    (hY : ∀ b : B, (1 : AdicCompletion (maximalIdeal O) O) ⊗ₜ[O] b ∈ Y → b = 0) :
    IsRegularLocalRing (Localization.AtPrime Y) := by
  classical
  obtain ⟨n, hn, hYn⟩ := Ideal.exists_le_maximal Y (Ideal.IsPrime.ne_top ‹_›)
  obtain ⟨φ, hφ⟩ := finiteAlgebra_localization_equiv_adicCompletion (V₀ := O) (E₀ := B) ⟨n, hn⟩
  set n₀ : Ideal B := n.comap (Algebra.TensorProduct.includeRight :
    B →ₐ[O] TensorProduct O (AdicCompletion (maximalIdeal O) O) B).toRingHom with hn₀
  have hdisj : Disjoint (n.primeCompl : Set (TensorProduct O (AdicCompletion (maximalIdeal O) O) B))
      (Y : Set _) := by
    rw [Set.disjoint_left]
    intro s hs hsY
    exact hs (hYn hsY)
  have hY₁ : (Y.map (algebraMap _ (Localization.AtPrime n))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint n.primeCompl _ Y ‹_› hdisj
  have hc₁ : (Y.map (algebraMap _ (Localization.AtPrime n))).comap
      (algebraMap _ (Localization.AtPrime n)) = Y :=
    IsLocalization.under_map_of_isPrime_disjoint n.primeCompl _ ‹_› hdisj
  have hy : ((Y.map (algebraMap _ (Localization.AtPrime n))).comap
      (φ.symm : AdicCompletion (maximalIdeal (Localization.AtPrime n₀)) (Localization.AtPrime n₀)
        →+* Localization.AtPrime n)).comap
      (algebraMap (Localization.AtPrime n₀)
        (AdicCompletion (maximalIdeal (Localization.AtPrime n₀)) (Localization.AtPrime n₀))) = ⊥ := by
    refine le_bot_iff.mp fun o ho => ?_
    obtain ⟨⟨e₀, s⟩, rfl⟩ := IsLocalization.mk'_surjective n₀.primeCompl o
    dsimp only at ho ⊢
    have h1 : algebraMap (Localization.AtPrime n₀)
        (AdicCompletion (maximalIdeal (Localization.AtPrime n₀)) (Localization.AtPrime n₀))
        (algebraMap B (Localization.AtPrime n₀) e₀) ∈
          (Y.map (algebraMap _ (Localization.AtPrime n))).comap
          (φ.symm : AdicCompletion (maximalIdeal (Localization.AtPrime n₀)) (Localization.AtPrime n₀)
            →+* Localization.AtPrime n) := by
      rw [← IsLocalization.mk'_spec (Localization.AtPrime n₀) e₀ s, map_mul]
      exact Ideal.mul_mem_right _ _ ho
    have h2 : algebraMap (Localization.AtPrime n₀)
        (AdicCompletion (maximalIdeal (Localization.AtPrime n₀)) (Localization.AtPrime n₀))
        (algebraMap B (Localization.AtPrime n₀) e₀) =
        φ (algebraMap _ (Localization.AtPrime n)
          ((1 : AdicCompletion (maximalIdeal O) O) ⊗ₜ[O] e₀)) :=
      (hφ e₀).symm
    rw [h2, Ideal.mem_comap, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply, ← Ideal.mem_comap,
      hc₁] at h1
    rw [hY e₀ h1, IsLocalization.mk'_zero]
    exact Ideal.zero_mem _
  have hreg := HB n₀ _ hy
  have hreg' := gRingPolynomialReduction_regular_comap φ.symm _ hreg
  have hreg'' := IsRegularLocalRing.of_ringEquiv
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization n.primeCompl
      (Y.map (algebraMap _ (Localization.AtPrime n)))).symm.toRingEquiv
  have key : ∀ (I : Ideal (TensorProduct O (AdicCompletion (maximalIdeal O) O) B)) [I.IsPrime],
      I = Y → IsRegularLocalRing (Localization.AtPrime I) →
      IsRegularLocalRing (Localization.AtPrime Y) := by
    intro I _ hI
    subst hI
    exact id
  exact key _ hc₁ hreg''

set_option maxHeartbeats 1000000 in

private lemma gRingPolynomialReduction_local {O : Type u} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] (P : Ideal O) [P.IsPrime]
    (L : Type u) [Field L] [Algebra O L] [Algebra P.ResidueField L]
    [IsScalarTower O P.ResidueField L] [FiniteDimensional P.ResidueField L]
    (HE : ∀ E : Subalgebra O L, E.FG → ∀ (n₀ : Ideal E) [n₀.IsPrime]
      (y : Ideal (AdicCompletion (maximalIdeal (Localization.AtPrime n₀)) (Localization.AtPrime n₀)))
      [y.IsPrime], y.comap (algebraMap (Localization.AtPrime n₀)
        (AdicCompletion (maximalIdeal (Localization.AtPrime n₀)) (Localization.AtPrime n₀))) = ⊥ →
        IsRegularLocalRing (Localization.AtPrime y)) :
    IsRegularRing (TensorProduct O (AdicCompletion (maximalIdeal O) O) L) := by
  classical
  let : Algebra (O ⧸ P) L :=
    ((algebraMap P.ResidueField L).comp (algebraMap (O ⧸ P) P.ResidueField)).toAlgebra
  have : IsScalarTower (O ⧸ P) P.ResidueField L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower O (O ⧸ P) L := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply O P.ResidueField L,
      IsScalarTower.algebraMap_apply O (O ⧸ P) P.ResidueField]
    rfl
  obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral (O ⧸ P) P.ResidueField L
  have : Algebra.IsIntegral O (O ⧸ P) :=
    Algebra.isIntegral_of_surjective Ideal.Quotient.mk_surjective
  have hbO : ∀ i, IsIntegral O (b i) := fun i => isIntegral_trans (b i) (hb i)
  set B : Subalgebra O L := Algebra.adjoin O (Set.range b) with hB
  have hBfg : B.FG := ⟨(Set.finite_range b).toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have : Module.Finite O B := by
    have hfg := fg_adjoin_of_finite (Set.finite_range b) (by rintro _ ⟨i, rfl⟩; exact hbO i)
    exact Module.Finite.iff_fg.mpr hfg
  have hbB : ∀ i, b i ∈ B := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  have : FaithfulSMul B L := (faithfulSMul_iff_algebraMap_injective B L).mpr Subtype.val_injective
  have hfr : IsFractionRing B L := by
    refine IsFractionRing.of_field B L fun z => ?_
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (O ⧸ P))
      (Finset.univ : Finset s) (fun i => b.repr z i)
    choose a ha using fun i => hd i (Finset.mem_univ i)
    obtain ⟨d', hd'⟩ := Ideal.Quotient.mk_surjective (d : O ⧸ P)
    have hd'' : algebraMap O (O ⧸ P) d' = d := hd'
    have e1 : algebraMap O L d' =
        algebraMap P.ResidueField L (algebraMap (O ⧸ P) P.ResidueField d) := by
      rw [IsScalarTower.algebraMap_apply O P.ResidueField L,
        IsScalarTower.algebraMap_apply O (O ⧸ P) P.ResidueField, hd'']
    have hdne : algebraMap O L d' ≠ 0 := by
      rw [e1]
      refine (map_ne_zero_iff _ (algebraMap P.ResidueField L).injective).mpr ?_
      exact (map_ne_zero_iff _ (IsFractionRing.injective (O ⧸ P) P.ResidueField)).mpr
        (nonZeroDivisors.coe_ne_zero d)
    have hmem : algebraMap O L d' * z ∈ B := by
      rw [← b.sum_repr z, Finset.mul_sum]
      refine Subalgebra.sum_mem _ fun i _ => ?_
      obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective (a i)
      have ha'' : algebraMap O (O ⧸ P) a' = a i := ha'
      have e2 : algebraMap O L a' =
          algebraMap P.ResidueField L (algebraMap (O ⧸ P) P.ResidueField (a i)) := by
        rw [IsScalarTower.algebraMap_apply O P.ResidueField L,
          IsScalarTower.algebraMap_apply O (O ⧸ P) P.ResidueField, ha'']
      have : algebraMap O L d' * (b.repr z i • b i) = a' • b i := by
        rw [Algebra.smul_def (b.repr z i) (b i), Algebra.smul_def a' (b i), ← mul_assoc, e1, e2,
          ha i, Algebra.smul_def, map_mul]
      rw [this]
      exact Subalgebra.smul_mem _ (hbB i) a'
    refine ⟨⟨_, hmem⟩, ⟨algebraMap O L d', B.algebraMap_mem d'⟩, ?_⟩
    show z = (algebraMap O L d' * z) / algebraMap O L d'
    rw [mul_div_cancel_left₀ _ hdne]
  have : IsNoetherianRing (AdicCompletion (maximalIdeal O) O) := completionFacts_isNoetherianRing O
  have : IsNoetherianRing (TensorProduct O (AdicCompletion (maximalIdeal O) O) B) :=
    Algebra.FiniteType.isNoetherianRing (AdicCompletion (maximalIdeal O) O) _
  let eE : TensorProduct O (AdicCompletion (maximalIdeal O) O) B ≃+*
      TensorProduct O B (AdicCompletion (maximalIdeal O) O) :=
    (Algebra.TensorProduct.comm O (AdicCompletion (maximalIdeal O) O) B).toRingEquiv
  have : IsNoetherianRing (TensorProduct O B (AdicCompletion (maximalIdeal O) O)) :=
    isNoetherianRing_of_ringEquiv _ eE
  have hT : IsRegularRing
      (TensorProduct B (TensorProduct O B (AdicCompletion (maximalIdeal O) O)) L) := by
    have hloc := IsLocalization.tensor (R := B)
      (S := TensorProduct O B (AdicCompletion (maximalIdeal O) O)) (A := L) (nonZeroDivisors B)
    refine gRingPolynomialReduction_isRegularRing_of_isLocalization
      (Algebra.algebraMapSubmonoid (TensorProduct O B (AdicCompletion (maximalIdeal O) O))
        (nonZeroDivisors B)) fun Y _ hdisj => ?_
    refine gRingPolynomialReduction_regular_comap eE Y
      (gRingPolynomialReduction_regular_core (HE B hBfg) (Y.comap eE) fun x hx => ?_)
    by_contra hx0
    rw [Ideal.mem_comap] at hx
    have hx' : eE ((1 : AdicCompletion (maximalIdeal O) O) ⊗ₜ[O] x) =
        algebraMap B (TensorProduct O B (AdicCompletion (maximalIdeal O) O)) x := rfl
    rw [hx'] at hx
    exact Set.disjoint_left.mp hdisj
      (Algebra.mem_algebraMapSubmonoid_of_mem (⟨x, mem_nonZeroDivisors_of_ne_zero hx0⟩ :
        nonZeroDivisors B)) hx
  exact IsRegularRing.of_ringEquiv
    ((Algebra.TensorProduct.comm B (TensorProduct O B (AdicCompletion (maximalIdeal O) O))
      L).toRingEquiv.trans
      ((Algebra.TensorProduct.cancelBaseChange O B B L
        (AdicCompletion (maximalIdeal O) O)).toRingEquiv.trans
        (Algebra.TensorProduct.comm O L (AdicCompletion (maximalIdeal O) O)).toRingEquiv))

set_option maxHeartbeats 1000000 in

private lemma gRingPolynomialReduction_hyp {A : Type u} [CommRing A]
    (H : ∀ (B : Type u) [CommRing B] [IsDomain B] [Algebra A B] [Algebra.FiniteType A B]
      (q : Ideal B) [q.IsPrime] (Aq : Type u) [CommRing Aq] [IsLocalRing Aq] [Algebra B Aq]
      [IsLocalization.AtPrime Aq q] (y : Ideal (AdicCompletion (maximalIdeal Aq) Aq)) [y.IsPrime],
      y.comap (algebraMap B (AdicCompletion (maximalIdeal Aq) Aq)) = ⊥ →
        IsRegularLocalRing (Localization.AtPrime y))
    (x : Ideal A) [x.IsPrime] {L : Type u} [Field L] [Algebra (Localization.AtPrime x) L]
    (s : Finset L) (E : Subalgebra (Localization.AtPrime x) L)
    (hE : Algebra.adjoin (Localization.AtPrime x) (s : Set L) = E) (n₀ : Ideal E) [n₀.IsPrime]
    (y : Ideal (AdicCompletion (maximalIdeal (Localization.AtPrime n₀)) (Localization.AtPrime n₀)))
    [y.IsPrime]
    (hy : y.comap (algebraMap (Localization.AtPrime n₀)
      (AdicCompletion (maximalIdeal (Localization.AtPrime n₀)) (Localization.AtPrime n₀))) = ⊥) :
    IsRegularLocalRing (Localization.AtPrime y) := by
  classical
  let : Algebra A L := ((algebraMap (Localization.AtPrime x) L).comp
    (algebraMap A (Localization.AtPrime x))).toAlgebra
  have : IsScalarTower A (Localization.AtPrime x) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  set B₀ := Algebra.adjoin A (s : Set L) with hB₀
  have hle : ∀ z ∈ B₀, z ∈ E := fun z hz => by
    rw [← hE]
    exact (Algebra.adjoin_le (S := (Algebra.adjoin (Localization.AtPrime x) (s : Set L)).restrictScalars A)
      fun w hw => Algebra.subset_adjoin hw) hz

  have hden : ∀ z ∈ E, ∃ a ∈ x.primeCompl, algebraMap A L a * z ∈ B₀ := by
    intro z hz
    rw [← hE] at hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      exact ⟨1, x.primeCompl.one_mem, by rw [map_one, one_mul]; exact Algebra.subset_adjoin hz⟩
    | algebraMap o =>
      obtain ⟨⟨a, t⟩, ht⟩ := IsLocalization.surj x.primeCompl o
      refine ⟨t, t.2, ?_⟩
      have : algebraMap A L t * algebraMap (Localization.AtPrime x) L o = algebraMap A L a := by
        rw [IsScalarTower.algebraMap_apply A (Localization.AtPrime x) L,
          IsScalarTower.algebraMap_apply A (Localization.AtPrime x) L a, ← map_mul, mul_comm, ht]
      rw [this]
      exact Subalgebra.algebraMap_mem _ a
    | add z w _ _ hz hw =>
      obtain ⟨a, ha, haz⟩ := hz
      obtain ⟨c, hc, hcw⟩ := hw
      refine ⟨a * c, x.primeCompl.mul_mem ha hc, ?_⟩
      have : algebraMap A L (a * c) * (z + w) =
          algebraMap A L c * (algebraMap A L a * z) + algebraMap A L a * (algebraMap A L c * w) := by
        rw [map_mul]
        ring
      rw [this]
      exact add_mem (mul_mem (Subalgebra.algebraMap_mem _ c) haz)
        (mul_mem (Subalgebra.algebraMap_mem _ a) hcw)
    | mul z w _ _ hz hw =>
      obtain ⟨a, ha, haz⟩ := hz
      obtain ⟨c, hc, hcw⟩ := hw
      refine ⟨a * c, x.primeCompl.mul_mem ha hc, ?_⟩
      have : algebraMap A L (a * c) * (z * w) = (algebraMap A L a * z) * (algebraMap A L c * w) := by
        rw [map_mul]
        ring
      rw [this]
      exact mul_mem haz hcw
  let ι : B₀ →+* E :=
    { toFun := fun b => ⟨b.1, hle b.1 b.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  have hι : Function.Injective ι := fun b c h =>
    Subtype.ext (congrArg (fun e : E => (e : L)) h)
  let cA : A → E := fun a => algebraMap (Localization.AtPrime x) E (algebraMap A _ a)
  have hcA : ∀ a ∈ x.primeCompl, cA a ∉ n₀ := fun a ha h =>
    Ideal.IsPrime.ne_top ‹_› (Ideal.eq_top_of_isUnit_mem _ h
      ((IsLocalization.map_units (Localization.AtPrime x) (⟨a, ha⟩ : x.primeCompl)).map
        (algebraMap (Localization.AtPrime x) E)))
  let : Algebra B₀ (Localization.AtPrime n₀) :=
    ((algebraMap E (Localization.AtPrime n₀)).comp ι).toAlgebra
  have hinjE : Function.Injective (algebraMap E (Localization.AtPrime n₀)) :=
    IsLocalization.injective (Localization.AtPrime n₀) (Ideal.primeCompl_le_nonZeroDivisors n₀)
  have hinj : Function.Injective (algebraMap B₀ (Localization.AtPrime n₀)) := hinjE.comp hι
  have : (n₀.comap ι).IsPrime := Ideal.comap_isPrime ι n₀
  have hloc : IsLocalization.AtPrime (Localization.AtPrime n₀) (n₀.comap ι) := by
    refine (isLocalization_iff _ _).mpr ⟨fun t => ?_, fun z => ?_, fun {b c} h => ?_⟩
    · exact IsLocalization.map_units (Localization.AtPrime n₀) (⟨ι t, t.2⟩ : n₀.primeCompl)
    · obtain ⟨⟨e, t⟩, hz⟩ := IsLocalization.surj n₀.primeCompl z
      obtain ⟨a, ha, hae⟩ := hden (e : L) e.2
      obtain ⟨c, hc, hct⟩ := hden ((t : E) : L) (t : E).2
      have hnum : algebraMap A L a * (e : L) * algebraMap A L c ∈ B₀ :=
        mul_mem hae (Subalgebra.algebraMap_mem _ c)
      have hdn : algebraMap A L c * ((t : E) : L) * algebraMap A L a ∈ B₀ :=
        mul_mem hct (Subalgebra.algebraMap_mem _ a)
      have h1 : ι ⟨_, hnum⟩ = cA a * e * cA c := Subtype.ext rfl
      have h2 : ι ⟨_, hdn⟩ = cA c * (t : E) * cA a := Subtype.ext rfl
      have hdq : (⟨_, hdn⟩ : B₀) ∈ (n₀.comap ι).primeCompl := by
        show ι ⟨_, hdn⟩ ∉ n₀
        rw [h2]
        intro hmem
        rcases Ideal.IsPrime.mem_or_mem ‹_› hmem with hmem | hmem
        · rcases Ideal.IsPrime.mem_or_mem ‹_› hmem with hmem | hmem
          · exact hcA c hc hmem
          · exact t.2 hmem
        · exact hcA a ha hmem
      refine ⟨⟨⟨_, hnum⟩, ⟨_, hdq⟩⟩, ?_⟩
      show z * algebraMap E (Localization.AtPrime n₀) (ι ⟨_, hdn⟩) =
        algebraMap E (Localization.AtPrime n₀) (ι ⟨_, hnum⟩)
      rw [h1, h2, map_mul, map_mul, map_mul, map_mul]
      linear_combination (algebraMap E (Localization.AtPrime n₀) (cA c) *
        algebraMap E (Localization.AtPrime n₀) (cA a)) * hz
    · exact ⟨1, by rw [hinj h]⟩
  have : IsDomain B₀ := inferInstance
  have : Algebra.FiniteType A B₀ := Algebra.FiniteType.adjoin_of_finite s.finite_toSet
  refine H B₀ (n₀.comap ι) (Localization.AtPrime n₀) y ?_
  refine le_bot_iff.mp fun b hb => ?_
  have h1 : algebraMap B₀ (Localization.AtPrime n₀) b ∈ y.comap (algebraMap (Localization.AtPrime n₀)
      (AdicCompletion (maximalIdeal (Localization.AtPrime n₀)) (Localization.AtPrime n₀))) := by
    rw [Ideal.mem_comap, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [Ideal.mem_comap, AdicCompletion.algebraMap_apply] at hb
    exact hb
  rw [hy, Ideal.mem_bot] at h1
  exact (Ideal.mem_bot).mpr (hinj (h1.trans (map_zero _).symm))

theorem gRingPolynomialReduction_isGRing {A : Type u} [CommRing A] [IsNoetherianRing A]
    (H : ∀ (B : Type u) [CommRing B] [IsDomain B] [Algebra A B] [Algebra.FiniteType A B]
      (q : Ideal B) [q.IsPrime] (Aq : Type u) [CommRing Aq] [IsLocalRing Aq] [Algebra B Aq]
      [IsLocalization.AtPrime Aq q] (y : Ideal (AdicCompletion (maximalIdeal Aq) Aq)) [y.IsPrime],
      y.comap (algebraMap B (AdicCompletion (maximalIdeal Aq) Aq)) = ⊥ →
        IsRegularLocalRing (Localization.AtPrime y)) :
    IsGRing A := by
  intro x _ P _ L _ _ _ _ _
  have : IsNoetherianRing (Localization.AtPrime x) :=
    IsLocalization.isNoetherianRing x.primeCompl _ inferInstance
  refine gRingPolynomialReduction_local P L fun E hE n₀ _ y _ hy => ?_
  obtain ⟨s, hs⟩ := hE
  exact gRingPolynomialReduction_hyp H x s E hs n₀ y hy

end Excellent

end LargeCharacteristic

end
