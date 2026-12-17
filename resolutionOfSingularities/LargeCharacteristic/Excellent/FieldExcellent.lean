import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.Stage.AffineOpens
import LargeCharacteristic.Excellent.CompletionFacts
import LargeCharacteristic.Foundations.FormalFibre
import LargeCharacteristic.Foundations.FiniteAlgebraProduct
import LargeCharacteristic.Foundations.DimensionFormula
import LargeCharacteristic.Foundations.PBasisFiniteType
import LargeCharacteristic.Foundations.PBasisCompletion
import LargeCharacteristic.PBasisExistence

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace LargeCharacteristic

namespace Excellent

variable {p : ℕ} [Fact p.Prime]

private lemma fieldExcellent_isRegularLocalRing_comap {R S : Type*} [CommRing R] [CommRing S]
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

private lemma fieldExcellent_isRegularRing_of_isLocalization {E T : Type*} [CommRing E]
    [CommRing T] [Algebra E T] [IsNoetherianRing E] (M : Submonoid E) [IsLocalization M T]
    (h : ∀ (Y : Ideal E) [Y.IsPrime], Disjoint (M : Set E) (Y : Set E) →
      IsRegularLocalRing (Localization.AtPrime Y)) : IsRegularRing T := by
  have : IsNoetherianRing T := IsLocalization.isNoetherianRing M T inferInstance
  rw [isRegularRing_iff]
  intro Y' _
  obtain ⟨hY, hd⟩ := (IsLocalization.isPrime_iff_isPrime_disjoint (M := M) (S := T) Y').mp ‹_›
  have hreg := h (Y'.comap (algebraMap E T)) hd
  have : IsLocalization.AtPrime (Localization.AtPrime Y') (Y'.comap (algebraMap E T)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (M := M) (p := Y') _
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv
    (Y'.comap (algebraMap E T)).primeCompl (Localization.AtPrime (Y'.comap (algebraMap E T)))
    (Localization.AtPrime Y')).toRingEquiv

set_option maxHeartbeats 1000000 in

private lemma fieldExcellent_regular_core {k O B : Type*} [Field k] [CharP k p] [CommRing O]
    [IsLocalRing O] [IsNoetherianRing O] [CommRing B] [IsDomain B] [Algebra O B]
    [Module.Finite O B] [Algebra k B] [Algebra.EssFiniteType k B]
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
        (algebraMap B (Localization.AtPrime n₀) e₀) ∈ (Y.map (algebraMap _ (Localization.AtPrime n))).comap
          (φ.symm : AdicCompletion (maximalIdeal (Localization.AtPrime n₀)) (Localization.AtPrime n₀)
            →+* Localization.AtPrime n) := by
      rw [← IsLocalization.mk'_spec (Localization.AtPrime n₀) e₀ s, map_mul]
      exact Ideal.mul_mem_right _ _ ho
    have h2 : algebraMap (Localization.AtPrime n₀)
        (AdicCompletion (maximalIdeal (Localization.AtPrime n₀)) (Localization.AtPrime n₀))
        (algebraMap B (Localization.AtPrime n₀) e₀) =
        φ (algebraMap _ (Localization.AtPrime n) ((1 : AdicCompletion (maximalIdeal O) O) ⊗ₜ[O] e₀)) :=
      (hφ e₀).symm
    rw [h2, Ideal.mem_comap, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply, ← Ideal.mem_comap,
      hc₁] at h1
    rw [hY e₀ h1, IsLocalization.mk'_zero]
    exact Ideal.zero_mem _
  have hreg := formalFibre_isRegularLocalRing (p := p) (k := k) (O := Localization.AtPrime n₀) ⊥ _ hy
  rw [Ideal.map_bot] at hreg
  have hreg' : IsRegularLocalRing (Localization.AtPrime ((Y.map (algebraMap _
      (Localization.AtPrime n))).comap (φ.symm : AdicCompletion (maximalIdeal (Localization.AtPrime n₀))
        (Localization.AtPrime n₀) →+* Localization.AtPrime n))) := by
    have := hreg
    exact IsRegularLocalRing.of_ringEquiv (RingEquiv.quotientBot _)
  have hreg'' := fieldExcellent_isRegularLocalRing_comap φ.symm _ hreg'
  have hreg''' := IsRegularLocalRing.of_ringEquiv
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization n.primeCompl
      (Y.map (algebraMap _ (Localization.AtPrime n)))).symm.toRingEquiv
  have key : ∀ (I : Ideal (TensorProduct O (AdicCompletion (maximalIdeal O) O) B)) [I.IsPrime],
      I = Y → IsRegularLocalRing (Localization.AtPrime I) →
      IsRegularLocalRing (Localization.AtPrime Y) := by
    intro I _ hI
    subst hI
    exact id
  exact key _ hc₁ hreg'''

set_option maxHeartbeats 1000000 in

private lemma fieldExcellent_gRing_local {k O : Type u} [Field k] [CharP k p] [CommRing O]
    [IsLocalRing O] [Algebra k O] [Algebra.EssFiniteType k O] (P : Ideal O) [P.IsPrime]
    (L : Type u) [Field L] [Algebra O L] [Algebra P.ResidueField L]
    [IsScalarTower O P.ResidueField L] [FiniteDimensional P.ResidueField L] :
    IsRegularRing (TensorProduct O (AdicCompletion (maximalIdeal O) O) L) := by
  classical
  have : IsNoetherianRing O := Algebra.EssFiniteType.isNoetherianRing k O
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
        rw [Algebra.smul_def (b.repr z i) (b i), Algebra.smul_def a' (b i), ← mul_assoc, e1, e2, ha i,
          Algebra.smul_def, map_mul]
      rw [this]
      exact Subalgebra.smul_mem _ (hbB i) a'
    refine ⟨⟨_, hmem⟩, ⟨algebraMap O L d', B.algebraMap_mem d'⟩, ?_⟩
    show z = (algebraMap O L d' * z) / algebraMap O L d'
    rw [mul_div_cancel_left₀ _ hdne]

  let : Algebra k B := ((algebraMap O B).comp (algebraMap k O)).toAlgebra
  have : IsScalarTower k O B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType k B := Algebra.EssFiniteType.comp k O B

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
    refine fieldExcellent_isRegularRing_of_isLocalization
      (Algebra.algebraMapSubmonoid (TensorProduct O B (AdicCompletion (maximalIdeal O) O))
        (nonZeroDivisors B)) fun Y _ hdisj => ?_
    refine fieldExcellent_isRegularLocalRing_comap eE Y
      (fieldExcellent_regular_core (p := p) (k := k) (Y.comap eE) fun x hx => ?_)
    by_contra hx0
    rw [Ideal.mem_comap] at hx
    have hx' : eE ((1 : AdicCompletion (maximalIdeal O) O) ⊗ₜ[O] x) =
        algebraMap B (TensorProduct O B (AdicCompletion (maximalIdeal O) O)) x := rfl
    rw [hx'] at hx
    exact Set.disjoint_left.mp hdisj
      (Algebra.mem_algebraMapSubmonoid_of_mem (⟨x, mem_nonZeroDivisors_of_ne_zero hx0⟩ :
        nonZeroDivisors B)) hx
  exact IsRegularRing.of_ringEquiv
    ((Algebra.TensorProduct.comm B (TensorProduct O B (AdicCompletion (maximalIdeal O) O)) L).toRingEquiv.trans
      ((Algebra.TensorProduct.cancelBaseChange O B B L (AdicCompletion (maximalIdeal O) O)).toRingEquiv.trans
        (Algebra.TensorProduct.comm O L (AdicCompletion (maximalIdeal O) O)).toRingEquiv))

theorem fieldExcellent_isGRing {k A : Type u} [Field k] [CharP k p] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] : IsGRing A := by
  intro x _ P _ L _ _ _ _ _
  have : Algebra.EssFiniteType A (Localization.AtPrime x) :=
    Algebra.EssFiniteType.of_isLocalization _ x.primeCompl
  have : Algebra.EssFiniteType k (Localization.AtPrime x) :=
    Algebra.EssFiniteType.comp k A (Localization.AtPrime x)
  exact fieldExcellent_gRing_local (p := p) (k := k) P L

private lemma fieldExcellent_regular_away {k B : Type u} [Field k] [CharP k p] [CommRing B]
    [Algebra k B] [Algebra.FiniteType k B] (q : Ideal B) [q.IsPrime]
    (hq : IsRegularLocalRing (Localization.AtPrime q)) :
    ∃ g ∉ q, ∀ (q' : Ideal B) [q'.IsPrime], g ∉ q' →
      IsRegularLocalRing (Localization.AtPrime q') := by
  obtain ⟨S, hS⟩ := PBasis.exists_isPBasis k (p := p)
  obtain ⟨g, hgq, hdom, B₀, e, h, s, z, hpb, -, -⟩ :=
    hS.exists_isPBasis_away_of_isRegularLocalRing q hq
  refine ⟨g, hgq, fun q' _ hgq' => ?_⟩
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have : IsNoetherianRing (Localization.Away g) :=
    IsLocalization.isNoetherianRing (Submonoid.powers g) _ inferInstance
  have : CharP (Localization.Away g) p :=
    charP_of_injective_algebraMap (algebraMap k (Localization.Away g)).injective p
  have hdisj : Disjoint (Submonoid.powers g : Set B) (q' : Set B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hgq' (Ideal.IsPrime.mem_of_pow_mem ‹_› n hn)
  have hQ : (q'.map (algebraMap B (Localization.Away g))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g) (Localization.Away g) q' ‹_›
      hdisj
  have hreg := hpb.isRegularLocalRing (q'.map (algebraMap B (Localization.Away g)))
  have hc : (q'.map (algebraMap B (Localization.Away g))).comap (algebraMap B (Localization.Away g))
      = q' :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers g) (Localization.Away g) ‹_›
      hdisj
  have hreg' := IsRegularLocalRing.of_ringEquiv
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization (Submonoid.powers g)
      (q'.map (algebraMap B (Localization.Away g)))).symm.toRingEquiv
  have key : ∀ (I : Ideal B) [I.IsPrime], I = q' → IsRegularLocalRing (Localization.AtPrime I) →
      IsRegularLocalRing (Localization.AtPrime q') := by
    intro I _ hI
    subst hI
    exact id
  exact key _ hc hreg'

theorem fieldExcellent_isJTwoRing {k A : Type u} [Field k] [CharP k p] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] : IsJTwoRing A := by
  intro B _ _ _
  let : Algebra k B := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType k B :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k A) inferInstance
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  obtain ⟨g, hgz, hg⟩ := fieldExcellent_regular_away (p := p) (k := k) z.asIdeal hz
  exact ⟨PrimeSpectrum.basicOpen g, fun y hy => hg y.asIdeal hy, PrimeSpectrum.isOpen_basicOpen,
    hgz⟩

private lemma fieldExcellent_height_eq_one {C : Type*} [CommRing C] [IsDomain C]
    (Q : Ideal C) [hQp : Q.IsPrime] (hQ : Q ≠ ⊥)
    (h : ∀ Q' : Ideal C, Q'.IsPrime → Q' < Q → Q' = ⊥) : Q.height = 1 := by
  rw [show Q.height = Order.height (⟨Q, hQp⟩ : PrimeSpectrum C) from
    PrimeSpectrum.height_eq_orderHeight ⟨Q, hQp⟩]
  apply le_antisymm
  · rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, Order.height_le_coe_iff]
    intro b hb
    have hb' : b.asIdeal = ⊥ := h b.asIdeal b.isPrime hb
    have h0 : Order.height b = 0 := by
      rw [Order.height_eq_zero]
      intro c _
      show b.asIdeal ≤ c.asIdeal
      rw [hb']
      exact bot_le
    rw [h0]
    exact Nat.cast_lt.mpr zero_lt_one
  · rw [Order.one_le_iff_ne_zero, ne_eq, Order.height_eq_zero]
    intro hmin
    have hle : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum C) ≤ ⟨Q, hQp⟩ := bot_le (a := Q)
    exact hQ (le_bot_iff.mp (hmin hle))

private lemma fieldExcellent_ringKrullDim_covBy {k B : Type*} [Field k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] (P Q : PrimeSpectrum B) (h : P ⋖ Q) :
    ringKrullDim (B ⧸ P.asIdeal) = ringKrullDim (B ⧸ Q.asIdeal) + 1 := by
  have hle : P.asIdeal ≤ Q.asIdeal := h.le
  have hker : RingHom.ker (Ideal.Quotient.mk P.asIdeal) ≤ Q.asIdeal := by
    rw [Ideal.mk_ker]
    exact hle
  set Q₀ : Ideal (B ⧸ P.asIdeal) := Q.asIdeal.map (Ideal.Quotient.mk P.asIdeal) with hQ₀
  have hQ₀p : Q₀.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hcomap : Q₀.comap (Ideal.Quotient.mk P.asIdeal) = Q.asIdeal := by
    rw [hQ₀, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker]
    exact sup_eq_left.mpr hle
  have hne : Q₀ ≠ ⊥ := by
    intro h0
    have : Q.asIdeal ≤ P.asIdeal := by
      rw [← hcomap, h0, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    exact (lt_irrefl _ (lt_of_lt_of_le h.lt this))
  have hbelow : ∀ Q' : Ideal (B ⧸ P.asIdeal), Q'.IsPrime → Q' < Q₀ → Q' = ⊥ := by
    intro Q' hQ' hlt
    have hc : (Q'.comap (Ideal.Quotient.mk P.asIdeal)).IsPrime := Ideal.comap_isPrime _ _
    have h1 : P.asIdeal ≤ Q'.comap (Ideal.Quotient.mk P.asIdeal) := by
      intro x hx
      show Ideal.Quotient.mk P.asIdeal x ∈ Q'
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact Q'.zero_mem
    have h2 : Q'.comap (Ideal.Quotient.mk P.asIdeal) < Q.asIdeal := by
      rw [← hcomap]
      refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq => hlt.ne ?_
      rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q', heq,
        Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    have h3 : Q'.comap (Ideal.Quotient.mk P.asIdeal) = P.asIdeal := by
      by_contra hne'
      exact h.2 (c := ⟨_, hc⟩) (lt_of_le_of_ne h1 fun heq => hne' (congrArg PrimeSpectrum.asIdeal heq).symm) h2
    rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q', h3,
      Ideal.map_quotient_self]
  have hdim := dimensionFormula_height_add_ringKrullDim_quotient k Q₀
  rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hle),
    fieldExcellent_height_eq_one Q₀ hne hbelow] at hdim
  rw [← hdim, add_comm]
  rfl

private lemma fieldExcellent_ringKrullDim_chain {k B : Type*} [Field k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] (d : PrimeSpectrum B → ℕ)
    (hd : ∀ P, ringKrullDim (B ⧸ P.asIdeal) = d P)
    (s : LTSeries (PrimeSpectrum B)) (hs : ∀ i : Fin s.length, s i.castSucc ⋖ s i.succ) :
    d s.head = d s.last + s.length := by
  have key : ∀ i (hi : i ≤ s.length), d s.head = d (s ⟨i, Nat.lt_succ_of_le hi⟩) + i := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have h1 := ih (Nat.le_of_succ_le hi)
      have h2 := fieldExcellent_ringKrullDim_covBy (k := k) _ _ (hs ⟨i, hi⟩)
      rw [hd, hd] at h2
      have h3 : d (s (Fin.castSucc ⟨i, hi⟩)) = d (s (Fin.succ ⟨i, hi⟩)) + 1 :=
        Nat.cast_injective (R := WithBot ℕ∞) (by push_cast; exact h2)
      have h4 : d (s ⟨i, Nat.lt_succ_of_le (Nat.le_of_succ_le hi)⟩) =
          d (s ⟨i + 1, Nat.lt_succ_of_le hi⟩) + 1 := h3
      omega
  exact key s.length le_rfl

private lemma fieldExcellent_isCatenaryRing {k B : Type u} [Field k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] : IsCatenaryRing B := by
  intro s t hh hl hs ht
  have hd : ∀ P : PrimeSpectrum B, ∃ n : ℕ, ringKrullDim (B ⧸ P.asIdeal) = n := fun P =>
    dimensionFormula_exists_ringKrullDim_eq (C := B ⧸ P.asIdeal) k
  choose d hd using hd
  have h1 := fieldExcellent_ringKrullDim_chain (k := k) d hd s hs
  have h2 := fieldExcellent_ringKrullDim_chain (k := k) d hd t ht
  rw [hh, hl] at h1
  omega

theorem fieldExcellent_isUniversallyCatenaryRing {k A : Type u} [Field k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] : IsUniversallyCatenaryRing A := by
  intro B _ _ _
  let : Algebra k B := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType k B :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k A) inferInstance
  exact fieldExcellent_isCatenaryRing (k := k)

theorem isExcellentRing_of_finiteType_field {k A : Type u} [Field k] [CharP k p] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] : IsExcellentRing A :=
  ⟨Algebra.FiniteType.isNoetherianRing k A, fieldExcellent_isGRing (p := p) (k := k),
    fieldExcellent_isJTwoRing (p := p) (k := k), fieldExcellent_isUniversallyCatenaryRing (k := k)⟩

theorem isExcellentRing_field (k : Type u) [Field k] [CharP k p] : IsExcellentRing k :=
  isExcellentRing_of_finiteType_field (p := p) (k := k)

theorem isExcellentScheme_of_locallyOfFiniteType {k : Type u} [Field k] [CharP k p]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] :
    IsExcellentScheme X := by
  intro x
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := (⊤ : X.Opens)) trivial
  let : Algebra k Γ(X, V) := (baseRingHom f ⟨V, hV⟩).toAlgebra
  have : Algebra.FiniteType k Γ(X, V) := finiteType_affineOpen f inferInstance ⟨V, hV⟩
  exact ⟨⟨V, hV⟩, hxV, isExcellentRing_of_finiteType_field (p := p) (k := k)⟩

end Excellent

end LargeCharacteristic

end
