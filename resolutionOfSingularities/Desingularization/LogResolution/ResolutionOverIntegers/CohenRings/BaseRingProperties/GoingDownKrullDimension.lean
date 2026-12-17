import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.ChartCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FlatDimensionFormula
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.LocalizedBlowupRing

open IsLocalRing

universe u

theorem ringKrullDim_quotient_eq_of_flat {O A : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [Algebra O A] [IsLocalHom (algebraMap O A)] [Module.Flat O A]
    (hm : (maximalIdeal O).map (algebraMap O A) = maximalIdeal A) (π : O) (hπ : π ∈ maximalIdeal O) :
    ringKrullDim (A ⧸ Ideal.span {algebraMap O A π}) = ringKrullDim (O ⧸ Ideal.span {π}) := by
  have hs : Ideal.span {algebraMap O A π} = (Ideal.span {π}).map (algebraMap O A) := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [hs]
  set I : Ideal O := Ideal.span {π} with hI
  have hIm : I ≤ maximalIdeal O := (Ideal.span_singleton_le_iff_mem _).2 hπ
  have hJm : I.map (algebraMap O A) ≤ maximalIdeal A := hm ▸ Ideal.map_mono hIm
  have : Nontrivial (O ⧸ I) := Ideal.Quotient.nontrivial_iff.2 fun h => (maximalIdeal.isMaximal O).ne_top (top_le_iff.1 (h ▸ hIm))
  have : Nontrivial (A ⧸ I.map (algebraMap O A)) :=
    Ideal.Quotient.nontrivial_iff.2 fun h => (maximalIdeal.isMaximal A).ne_top (top_le_iff.1 (h ▸ hJm))
  have : IsLocalRing (O ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsLocalRing (A ⧸ I.map (algebraMap O A)) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor A I
  have : Module.Flat (O ⧸ I) (A ⧸ I.map (algebraMap O A)) := Module.Flat.of_linearEquiv e.toLinearEquiv
  have h1 : (maximalIdeal O).map (Ideal.Quotient.mk I) = maximalIdeal (O ⧸ I) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have h2 : (maximalIdeal A).map (Ideal.Quotient.mk (I.map (algebraMap O A))) = maximalIdeal (A ⧸ I.map (algebraMap O A)) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have h3 : (maximalIdeal (O ⧸ I)).map (algebraMap (O ⧸ I) (A ⧸ I.map (algebraMap O A))) =
      maximalIdeal (A ⧸ I.map (algebraMap O A)) := by
    rw [← h1, ← h2, ← hm, Ideal.map_map, Ideal.map_map]
    congr 1
  have : IsLocalHom (algebraMap (O ⧸ I) (A ⧸ I.map (algebraMap O A))) :=
    ((IsLocalRing.local_hom_TFAE _).out 1 3).2 h3.le
  have h := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.ringKrullDim_eq_add_closedFiber_of_flat (O ⧸ I) (A ⧸ I.map (algebraMap O A))
  rw [h, h3]
  have hF := Ideal.Quotient.field (maximalIdeal (A ⧸ I.map (algebraMap O A)))
  have : ringKrullDim ((A ⧸ I.map (algebraMap O A)) ⧸ maximalIdeal (A ⧸ I.map (algebraMap O A))) = 0 :=
    ringKrullDim_eq_zero_of_isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 inferInstance)
  rw [this, add_zero]

theorem ringKrullDim_quotient_eq_of_isLocalHom {O O' : Type u} [CommRing O] [IsLocalRing O] [CommRing O'] [IsLocalRing O'] (ρ : O →+* O') [IsLocalHom ρ]
    (π : O) (hπ : π ∈ maximalIdeal O)
    (hI : ∀ P Q : Ideal O', P.IsPrime → Q.IsPrime → ρ π ∈ P → P.comap ρ = Q.comap ρ → P = Q)
    (hG : ∀ (P : Ideal O') (q : Ideal O), P.IsPrime → q.IsPrime → ρ π ∈ P → π ∈ q → q ≤ P.comap ρ →
      ∃ P' : Ideal O', P'.IsPrime ∧ P' ≤ P ∧ P'.comap ρ = q) :
    ringKrullDim (O ⧸ Ideal.span {π}) = ringKrullDim (O' ⧸ Ideal.span {ρ π}) := by
  rw [ringKrullDim_quotient, ringKrullDim_quotient]
  have mem : ∀ {A : Type u} [CommRing A] (a : A) (P : PrimeSpectrum A),
      P ∈ PrimeSpectrum.zeroLocus ((Ideal.span {a} : Ideal A) : Set A) ↔ a ∈ P.asIdeal := fun a P => by
    rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Ideal.span_singleton_le_iff_mem]
  let g : PrimeSpectrum.zeroLocus ((Ideal.span {ρ π} : Ideal O') : Set O') →
      PrimeSpectrum.zeroLocus ((Ideal.span {π} : Ideal O) : Set O) := fun P =>
    ⟨⟨P.1.asIdeal.comap ρ, Ideal.comap_isPrime ρ P.1.asIdeal⟩, (mem _ _).2 ((mem (ρ π) P.1).1 P.2)⟩
  have hle : ∀ P Q, g P ≤ g Q ↔ P ≤ Q := by
    intro P Q
    refine ⟨fun h => ?_, fun h => Ideal.comap_mono h⟩
    obtain ⟨P', h1, h2, h3⟩ := hG Q.1.asIdeal (P.1.asIdeal.comap ρ) Q.1.isPrime (Ideal.comap_isPrime ρ _)
      ((mem _ _).1 Q.2) ((mem (ρ π) P.1).1 P.2) h
    have : P.1.asIdeal = P' := hI _ _ P.1.isPrime h1 ((mem _ _).1 P.2) h3.symm
    change P.1.asIdeal ≤ Q.1.asIdeal
    rw [this]; exact h2
  have hs : Function.Surjective g := by
    intro q
    have hm : (maximalIdeal O').comap ρ = maximalIdeal O := IsLocalRing.maximalIdeal_comap ρ
    obtain ⟨P', h1, -, h3⟩ := hG (maximalIdeal O') q.1.asIdeal inferInstance q.1.isPrime (map_nonunit ρ π hπ)
      ((mem _ _).1 q.2) (by rw [hm]; exact le_maximalIdeal q.1.isPrime.ne_top)
    refine ⟨⟨⟨P', h1⟩, (mem _ _).2 ?_⟩, Subtype.ext (PrimeSpectrum.ext h3)⟩
    have : π ∈ P'.comap ρ := h3 ▸ (mem _ _).1 q.2
    exact this
  exact (Order.krullDim_eq_of_orderIso
    (RelIso.ofSurjective (OrderEmbedding.ofMapLEIff g hle) hs)).symm

theorem exists_maximalIdeal_pow_le_map_of_comap_injOn {O O' : Type u} [CommRing O] [IsLocalRing O] [CommRing O'] [IsLocalRing O'] [IsNoetherianRing O']
    (ρ : O →+* O') [IsLocalHom ρ] (π : O) (hπ : π ∈ maximalIdeal O)
    (hI : ∀ P Q : Ideal O', P.IsPrime → Q.IsPrime → ρ π ∈ P → P.comap ρ = Q.comap ρ → P = Q) :
    ∃ k : ℕ, maximalIdeal O' ^ k ≤ (maximalIdeal O).map ρ := by
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ (IsNoetherian.noetherian _)
  rw [Ideal.radical_eq_sInf]
  refine le_sInf ?_
  rintro P ⟨h1, h2⟩
  have hm : (maximalIdeal O').comap ρ = maximalIdeal O := IsLocalRing.maximalIdeal_comap ρ
  have h3 : maximalIdeal O ≤ P.comap ρ := Ideal.map_le_iff_le_comap.1 h1
  have h4 : P.comap ρ = maximalIdeal O :=
    ((maximalIdeal.isMaximal O).eq_of_le (Ideal.comap_isPrime ρ P).ne_top h3).symm
  exact (hI P _ h2 inferInstance (h3 hπ) (h4.trans hm.symm)).ge

section

variable {R B O O' : Type u} [CommRing R] [CommRing B] (f : R →+* B) (z : Ideal B) [z.IsPrime]
  [CommRing O] [IsLocalRing O] [Algebra R O] [IsLocalization.AtPrime O (z.comap f)]
  [CommRing O'] [IsLocalRing O'] [Algebra B O'] [IsLocalization.AtPrime O' z] (ρ : O →+* O')

def InjectiveOnPrimesOver (f : R →+* B) (π : R) : Prop :=
  ∀ z z' : Ideal B, z.IsPrime → z'.IsPrime → f π ∈ z → z.comap f = z'.comap f → z = z'

def GoingDownOver (f : R →+* B) (π : R) (z : Ideal B) : Prop :=
  ∀ (z' : Ideal B) (q : Ideal R), z'.IsPrime → q.IsPrime → z' ≤ z → f π ∈ z' → π ∈ q → q ≤ z'.comap f →
    ∃ z'' : Ideal B, z''.IsPrime ∧ z'' ≤ z' ∧ z''.comap f = q

omit [z.IsPrime] [IsLocalRing O] [IsLocalRing O'] [IsLocalization.AtPrime O (z.comap f)] [IsLocalization.AtPrime O' z] in
theorem comap_comap_eq_comap_comap (hρ : ∀ r, ρ (algebraMap R O r) = algebraMap B O' (f r)) (P : Ideal O') :
    (P.comap ρ).comap (algebraMap R O) = (P.comap (algebraMap B O')).comap f := by
  ext r; simp only [Ideal.mem_comap, hρ]

omit [IsLocalRing O] [IsLocalRing O'] [IsLocalization.AtPrime O (z.comap f)] in
include z in
theorem eq_of_comap_eq_of_injectiveOnPrimesOver (hρ : ∀ r, ρ (algebraMap R O r) = algebraMap B O' (f r)) (π : R) (hinj : InjectiveOnPrimesOver f π)
    (P Q : Ideal O') (hP : P.IsPrime) (hQ : Q.IsPrime) (hπ : ρ (algebraMap R O π) ∈ P) (h : P.comap ρ = Q.comap ρ) :
    P = Q := by
  apply (IsLocalization.orderEmbedding z.primeCompl O').injective
  refine hinj _ _ (Ideal.comap_isPrime _ P) (Ideal.comap_isPrime _ Q) (by rw [hρ] at hπ; exact hπ) ?_
  exact (comap_comap_eq_comap_comap f ρ hρ P).symm.trans ((congrArg _ h).trans (comap_comap_eq_comap_comap f ρ hρ Q))

omit [IsLocalRing O] in
theorem exists_isPrime_le_comap_eq_of_goingDownOver (hρ : ∀ r, ρ (algebraMap R O r) = algebraMap B O' (f r)) (π : R) (hd : GoingDownOver f π z)
    (P : Ideal O') (q : Ideal O) (hP : P.IsPrime) (hq : q.IsPrime) (hπ : ρ (algebraMap R O π) ∈ P)
    (hπq : algebraMap R O π ∈ q) (h : q ≤ P.comap ρ) : ∃ P' : Ideal O', P'.IsPrime ∧ P' ≤ P ∧ P'.comap ρ = q := by
  have hz : P.comap (algebraMap B O') ≤ z := fun b hb =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff O' z b).1 (le_maximalIdeal hP.ne_top hb)
  obtain ⟨z'', h1, h2, h3⟩ := hd (P.comap (algebraMap B O')) (q.comap (algebraMap R O)) (Ideal.comap_isPrime _ P)
    (Ideal.comap_isPrime _ q) hz (by rw [hρ] at hπ; exact hπ) hπq
    (by rw [← comap_comap_eq_comap_comap f ρ hρ]; exact Ideal.comap_mono h)
  have hdis : Disjoint (z.primeCompl : Set B) (z'' : Set B) :=
    Set.disjoint_left.2 fun b hb hb' => hb (hz (h2 hb'))
  refine ⟨z''.map (algebraMap B O'), IsLocalization.isPrime_of_isPrime_disjoint z.primeCompl O' z'' h1 hdis,
    Ideal.map_le_iff_le_comap.2 h2, ?_⟩
  apply (IsLocalization.orderEmbedding (z.comap f).primeCompl O).injective
  change ((z''.map (algebraMap B O')).comap ρ).comap (algebraMap R O) = q.comap (algebraMap R O)
  have hc : (z''.map (algebraMap B O')).comap (algebraMap B O') = z'' :=
    IsLocalization.under_map_of_isPrime_disjoint z.primeCompl O' h1 hdis
  rw [comap_comap_eq_comap_comap f ρ hρ, hc, h3]

theorem exists_maximalIdeal_pow_le_map_of_injectiveOnPrimesOver [IsNoetherianRing O'] [IsLocalHom ρ] (hρ : ∀ r, ρ (algebraMap R O r) = algebraMap B O' (f r)) (π : R)
    (hπ : f π ∈ z) (hinj : InjectiveOnPrimesOver f π) : ∃ k : ℕ, maximalIdeal O' ^ k ≤ (maximalIdeal O).map ρ :=
  exists_maximalIdeal_pow_le_map_of_comap_injOn ρ (algebraMap R O π) ((IsLocalization.AtPrime.to_map_mem_maximal_iff O (z.comap f) π).2 hπ)
    (eq_of_comap_eq_of_injectiveOnPrimesOver f z ρ hρ π hinj)

theorem ringKrullDim_quotient_eq_of_goingDownOver [IsLocalHom ρ] (hρ : ∀ r, ρ (algebraMap R O r) = algebraMap B O' (f r)) (π : R)
    (hπ : f π ∈ z) (hinj : InjectiveOnPrimesOver f π) (hd : GoingDownOver f π z) :
    ringKrullDim (O ⧸ Ideal.span {algebraMap R O π}) = ringKrullDim (O' ⧸ Ideal.span {ρ (algebraMap R O π)}) :=
  ringKrullDim_quotient_eq_of_isLocalHom ρ _ ((IsLocalization.AtPrime.to_map_mem_maximal_iff O (z.comap f) π).2 hπ) (eq_of_comap_eq_of_injectiveOnPrimesOver f z ρ hρ π hinj)
    (exists_isPrime_le_comap_eq_of_goingDownOver f z ρ hρ π hd)

theorem residueFieldMap_finite_of_injectiveOnPrimesOver [IsLocalHom ρ] (hρ : ∀ r, ρ (algebraMap R O r) = algebraMap B O' (f r)) (π : R) (hπ : f π ∈ z)
    (hft : ((Ideal.Quotient.mk (Ideal.span {f π})).comp f).FiniteType) (hinj : InjectiveOnPrimesOver f π) :
    (ResidueField.map ρ).Finite := by
  classical
  letI : Algebra (ResidueField O) (ResidueField O') := (ResidueField.map ρ).toAlgebra
  let β : B →+* ResidueField O' := (residue O').comp (algebraMap B O')
  let α : R →+* ResidueField O := (residue O).comp (algebraMap R O)
  have hβα : ∀ r, β (f r) = algebraMap (ResidueField O) (ResidueField O') (α r) := fun r => by
    change residue O' (algebraMap B O' (f r)) = ResidueField.map ρ (residue O (algebraMap R O r))
    rw [ResidueField.map_residue, hρ]
  have hβ : ∀ b, β b = 0 ↔ b ∈ z := fun b =>
    (residue_eq_zero_iff _).trans (IsLocalization.AtPrime.to_map_mem_maximal_iff O' z b)
  have hα : ∀ r, α r = 0 ↔ f r ∈ z := fun r =>
    (residue_eq_zero_iff _).trans (IsLocalization.AtPrime.to_map_mem_maximal_iff O (z.comap f) r)
  let β' : B ⧸ Ideal.span {f π} →+* ResidueField O' :=
    Ideal.Quotient.lift _ β fun a ha => (hβ a).2 ((Ideal.span_singleton_le_iff_mem _).2 hπ ha)
  letI : Algebra R (B ⧸ Ideal.span {f π}) := ((Ideal.Quotient.mk (Ideal.span {f π})).comp f).toAlgebra
  obtain ⟨s, hs⟩ : (⊤ : Subalgebra R (B ⧸ Ideal.span {f π})).FG := hft.out
  let T : Subalgebra (ResidueField O) (ResidueField O') := Algebra.adjoin _ (s.image β' : Set (ResidueField O'))
  have hT : ∀ b, β b ∈ T := by
    intro b
    have key : ∀ x ∈ Algebra.adjoin R (s : Set (B ⧸ Ideal.span {f π})), β' x ∈ T := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin (by simpa using ⟨x, hx, rfl⟩)
      | algebraMap r =>
        have : β' (algebraMap R (B ⧸ Ideal.span {f π}) r) = β (f r) := rfl
        rw [this, hβα]; exact T.algebraMap_mem _
      | add x y _ _ h1 h2 => rw [map_add]; exact T.add_mem h1 h2
      | mul x y _ _ h1 h2 => rw [map_mul]; exact T.mul_mem h1 h2
    exact key (Ideal.Quotient.mk _ b) (hs ▸ Algebra.mem_top)
  have hden : ∀ t ∈ T, ∃ r b, f r ∉ z ∧ β (f r) * t = β b := by
    have hz : z.IsPrime := inferInstance
    intro t ht
    induction ht using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨1, b, by rw [map_one]; exact (Ideal.ne_top_iff_one _).1 hz.ne_top, by rw [map_one, map_one, one_mul]; rfl⟩
    | algebraMap c =>
      obtain ⟨o, rfl⟩ := residue_surjective c
      obtain ⟨⟨a, u⟩, h⟩ := IsLocalization.surj (z.comap f).primeCompl o
      refine ⟨u, f a, u.2, ?_⟩
      rw [hβα, hβα, ← map_mul]
      congr 1
      change residue O _ * residue O o = residue O _
      rw [← map_mul, mul_comm]; exact congrArg _ h
    | add x y _ _ h1 h2 =>
      obtain ⟨r, b, hr, e⟩ := h1
      obtain ⟨r', b', hr', e'⟩ := h2
      refine ⟨r * r', f r' * b + f r * b', by rw [map_mul]; exact fun h => (hz.mem_or_mem h).elim hr hr', ?_⟩
      simp only [map_mul, map_add, ← e, ← e']; ring
    | mul x y _ _ h1 h2 =>
      obtain ⟨r, b, hr, e⟩ := h1
      obtain ⟨r', b', hr', e'⟩ := h2
      refine ⟨r * r', b * b', by rw [map_mul]; exact fun h => (hz.mem_or_mem h).elim hr hr', ?_⟩
      simp only [map_mul, ← e, ← e']; ring
  let γ : B →+* T := β.codRestrict T.toSubring hT
  have hQ : ∀ Q : Ideal T, Q.IsPrime → Q = ⊥ := by
    intro Q hQ
    have h1 : z ≤ Q.comap γ := fun b hb => by
      have : γ b = 0 := Subtype.ext ((hβ b).2 hb)
      rw [Ideal.mem_comap, this]; exact Q.zero_mem
    have h2 : z.comap f = (Q.comap γ).comap f := by
      refine le_antisymm (Ideal.comap_mono h1) fun r hr => ?_
      by_contra hn
      have hu : IsUnit (γ (f r)) := by
        have : γ (f r) = algebraMap (ResidueField O) T (α r) := Subtype.ext (hβα r)
        rw [this]; exact (IsUnit.mk0 _ fun h => hn ((hα r).1 h)).map _
      exact hQ.ne_top (Q.eq_top_of_isUnit_mem hr hu)
    have h3 : z = Q.comap γ := hinj _ _ inferInstance (Ideal.comap_isPrime γ Q) hπ h2
    refine eq_bot_iff.2 fun t ht => ?_
    obtain ⟨r, b, hr, e⟩ := hden t t.2
    have e' : γ (f r) * t = γ b := Subtype.ext e
    have hb : b ∈ z := by rw [h3, Ideal.mem_comap, ← e']; exact Q.mul_mem_left _ ht
    rw [(hβ b).2 hb] at e
    exact Subtype.ext ((mul_eq_zero.1 e).resolve_left fun h => hr ((hβ _).1 h))
  have hinv : ∀ t ∈ T, t⁻¹ ∈ T := by
    intro t ht
    by_cases h0 : t = 0
    · rw [h0, inv_zero]; exact T.zero_mem
    have hu : IsUnit (⟨t, ht⟩ : T) := by
      by_contra hn
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {(⟨t, ht⟩ : T)}) (by rwa [Ne, Ideal.span_singleton_eq_top])
      have := hQ M hM.isPrime ▸ hle (Ideal.mem_span_singleton_self _)
      exact h0 (congrArg Subtype.val (Ideal.mem_bot.1 this))
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have : t⁻¹ = v := inv_eq_of_mul_eq_one_right (congrArg Subtype.val hv)
    rw [this]; exact v.2
  have htop : T = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨o, rfl⟩ := residue_surjective x
    obtain ⟨⟨a, u⟩, h⟩ := IsLocalization.surj z.primeCompl o
    have hu : β u ≠ 0 := fun h => u.2 ((hβ _).1 h)
    have : residue O' o = β a * (β u)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hu]
      change residue O' o * residue O' _ = residue O' _
      rw [← map_mul]; exact congrArg _ h
    rw [this]; exact T.mul_mem (hT a) (hinv _ (hT u))
  have : Algebra.FiniteType (ResidueField O) (ResidueField O') := ⟨⟨s.image β', htop⟩⟩
  exact finite_of_finite_type_of_isJacobsonRing (ResidueField O) (ResidueField O')

theorem ringKrullDim_completion_quotient_span_eq [IsNoetherianRing O] [IsNoetherianRing O'] [IsLocalHom ρ]
    (hρ : ∀ r, ρ (algebraMap R O r) = algebraMap B O' (f r)) (π : R) (hπ : f π ∈ z) (hinj : InjectiveOnPrimesOver f π)
    (hd : GoingDownOver f π z) {A A' : Type u} [CommRing A] [IsLocalRing A] [Algebra O A] [IsLocalHom (algebraMap O A)]
    [CommRing A'] [IsLocalRing A'] [Algebra O' A'] [IsLocalHom (algebraMap O' A')]
    (cA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.IsCompletionOf O A) (cA' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.IsCompletionOf O' A') :
    ringKrullDim (A ⧸ Ideal.span {algebraMap O A (algebraMap R O π)}) =
      ringKrullDim (A' ⧸ Ideal.span {algebraMap O' A' (ρ (algebraMap R O π))}) := by
  have hm := (IsLocalization.AtPrime.to_map_mem_maximal_iff O (z.comap f) π).2 hπ
  have := cA.noeth
  have := cA'.noeth
  have := cA.ff
  have := cA'.ff
  rw [ringKrullDim_quotient_eq_of_flat cA.maxl _ hm, ringKrullDim_quotient_eq_of_flat cA'.maxl _ (map_nonunit ρ _ hm), ringKrullDim_quotient_eq_of_goingDownOver f z ρ hρ π hπ hinj hd]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.LocalizedBlowupRing
