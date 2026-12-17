import LargeCharacteristic.PBasis
import LargeCharacteristic.TaylorExistence
import LargeCharacteristic.Foundations.FormalFibreCore
import LargeCharacteristic.Foundations.FormalFibreTransfer
import LargeCharacteristic.Foundations.CompletionQuotient
import LargeCharacteristic.Foundations.EssFiniteTypePresentation
import LargeCharacteristic.Foundations.Dimension
import LargeCharacteristic.Foundations.Cohen
import LargeCharacteristic.PBasisAway
import LargeCharacteristic.Foundations.DualDerivations

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

theorem formalFibre_flat (k : Type*) [Field k] {O : Type*} [CommRing O] [IsLocalRing O]
    [Algebra k O] [Algebra.EssFiniteType k O] : Module.Flat O (AdicCompletion (maximalIdeal O) O) := by
  have := Algebra.EssFiniteType.isNoetherianRing k O
  infer_instance

variable {p : ℕ} {k : Type*} [Field k] {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O]
  [Algebra k O] [Algebra.EssFiniteType k O]

private lemma formalFibre_setup [Fact p.Prime] [CharP k p] :
    ∃ (B : Set k) (_ : IsPBasis p (Subtype.val : B → k)) (m : ℕ)
      (q : Ideal (MvPolynomial (Fin m) k)) (_ : q.IsPrime)
      (φ : Localization.AtPrime q →+* O)
      (ψ : AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q) →+*
        AdicCompletion (maximalIdeal O) O),
      Function.Surjective φ ∧ Function.Surjective ψ ∧
      RingHom.ker ψ = (RingHom.ker φ).map (algebraMap (Localization.AtPrime q)
        (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) ∧
      ∀ x, ψ (algebraMap (Localization.AtPrime q)
        (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)) x) =
        algebraMap O (AdicCompletion (maximalIdeal O) O) (φ x) := by
  obtain ⟨B, hB⟩ := exists_isPBasis (p := p) k
  obtain ⟨m, q, hq, f, hf⟩ := essFiniteTypePresentation_exists (k := k) (A := O)
  have : IsNoetherianRing (Localization.AtPrime q) :=
    IsLocalization.isNoetherianRing q.primeCompl _ inferInstance
  have hK : (maximalIdeal (Localization.AtPrime q)).map (f : Localization.AtPrime q →+* O) =
      maximalIdeal O := map_maximalIdeal_of_surjective _ hf
  obtain ⟨E, hE⟩ := completionQuotient_exists_ringEquiv (f : Localization.AtPrime q →+* O) hf
    (maximalIdeal (Localization.AtPrime q)) (maximalIdeal O) hK
  refine ⟨B, hB, m, q, hq, f, E.toRingHom.comp (Ideal.Quotient.mk _), hf,
    E.surjective.comp Ideal.Quotient.mk_surjective, ?_, fun x => hE x⟩
  ext z
  rw [RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    map_eq_zero_iff _ E.injective, Ideal.Quotient.eq_zero_iff_mem]

private lemma formalFibre_fibre_regular [Fact p.Prime] [CharP k p] (P : Ideal O) [P.IsPrime] :
    ∃ c n : ℕ, ∀ (y : Ideal (AdicCompletion (maximalIdeal O) O)) [y.IsPrime],
      y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P →
      IsRegularLocalRing (Localization.AtPrime y ⧸ P.map (algebraMap O (Localization.AtPrime y))) ∧
      ringKrullDim (Localization.AtPrime y ⧸ P.map (algebraMap O (Localization.AtPrime y))) + c +
        ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸ y) = n := by
  obtain ⟨B, hB, m, q, hq, φ, ψ, hφ, hψ, hker, hcompat⟩ := formalFibre_setup (p := p) (k := k) (O := O)
  obtain ⟨f, hfdef⟩ : ∃ f : MvPolynomial (Fin m) k →+* O,
      f = φ.comp (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime q)) := ⟨_, rfl⟩
  have hψf : ∀ t, ψ (algebraMap (MvPolynomial (Fin m) k)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)) t) =
      algebraMap O (AdicCompletion (maximalIdeal O) O) (f t) := by
    intro t
    rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin m) k) (Localization.AtPrime q), hcompat,
      hfdef, RingHom.comp_apply]
  have hr : (P.comap f).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨n, hHreg, hht⟩ := formalFibreCore_isRegularRing hB m q
  obtain ⟨B₁, -, hcore⟩ := formalFibreCore_isRegularLocalRing hB m q (P.comap f)
  refine ⟨B₁.card, n, fun y _ hy => ?_⟩
  have hYr : (y.comap ψ).comap (algebraMap (MvPolynomial (Fin m) k)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) =
        P.comap f := by
    ext t
    rw [Ideal.mem_comap, Ideal.mem_comap, hψf, ← Ideal.mem_comap, hy, Ideal.mem_comap]
  obtain ⟨hreg, hdim, -⟩ := hcore (y.comap ψ) hYr

  have hJ : RingHom.ker φ ≤ (P.comap f).map (algebraMap (MvPolynomial (Fin m) k)
      (Localization.AtPrime q)) := by
    intro x hx
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl x
    rw [RingHom.mem_ker] at hx
    rw [IsLocalization.mem_map_algebraMap_iff q.primeCompl]
    refine ⟨⟨⟨t, ?_⟩, s⟩, IsLocalization.mk'_spec _ _ _⟩
    rw [Ideal.mem_comap, hfdef, RingHom.comp_apply, ← IsLocalization.mk'_spec
      (Localization.AtPrime q) t s, map_mul, hx, zero_mul]
    exact zero_mem _
  have hkerle : RingHom.ker ψ ≤ (P.comap f).map (algebraMap (MvPolynomial (Fin m) k)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) := by
    rw [hker, IsScalarTower.algebraMap_eq (MvPolynomial (Fin m) k) (Localization.AtPrime q)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)),
      ← Ideal.map_map]
    exact Ideal.map_mono hJ

  have hfP : (P.comap f).map f = P := by
    apply le_antisymm Ideal.map_comap_le
    intro z hz
    obtain ⟨w, rfl⟩ := hφ z
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl w
    have hs : IsUnit (φ (algebraMap _ (Localization.AtPrime q) (s : MvPolynomial (Fin m) k))) :=
      (IsLocalization.map_units (Localization.AtPrime q) s).map φ
    have ht : f t = φ (IsLocalization.mk' (Localization.AtPrime q) t s) *
        φ (algebraMap _ (Localization.AtPrime q) (s : MvPolynomial (Fin m) k)) := by
      rw [hfdef, RingHom.comp_apply, ← map_mul, IsLocalization.mk'_spec]
    have htP : t ∈ P.comap f := by
      rw [Ideal.mem_comap, ht]; exact Ideal.mul_mem_right _ _ hz
    obtain ⟨u, hu⟩ := hs
    have : φ (IsLocalization.mk' (Localization.AtPrime q) t s) = f t * ↑u⁻¹ := by
      rw [ht, ← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ htP)
  have hI1 : ((P.comap f).map (algebraMap (MvPolynomial (Fin m) k)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)))).map
        (algebraMap _ (Localization.AtPrime (y.comap ψ))) =
      (P.comap f).map (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime (y.comap ψ))) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hI2 : (((P.comap f).map (algebraMap (MvPolynomial (Fin m) k)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)))).map ψ).map
        (algebraMap _ (Localization.AtPrime y)) = P.map (algebraMap O (Localization.AtPrime y)) := by
    have hcomp : ψ.comp (algebraMap (MvPolynomial (Fin m) k)
        (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) =
        (algebraMap O (AdicCompletion (maximalIdeal O) O)).comp f := RingHom.ext hψf
    rw [Ideal.map_map (algebraMap (MvPolynomial (Fin m) k)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) ψ, hcomp,
      ← Ideal.map_map f, hfP, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  obtain ⟨e, -⟩ := formalFibreTransfer_equiv ψ hψ y _ hkerle
  let e' := ((Ideal.quotEquivOfEq hI1).symm.trans e).trans (Ideal.quotEquivOfEq hI2)
  refine ⟨IsRegularLocalRing.of_ringEquiv e', ?_⟩
  rw [← ringKrullDim_eq_of_ringEquiv e', hdim]

  have hY : (y.comap ψ).IsPrime := Ideal.comap_isPrime _ _
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (y.comap ψ)]
  have hquot : RingHom.ker ((Ideal.Quotient.mk y).comp ψ) = y.comap ψ := by
    ext z; rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap]
  have eq := (Ideal.quotEquivOfEq hquot.symm).trans (RingHom.quotientKerEquivOfSurjective
    (Ideal.Quotient.mk_surjective.comp hψ : Function.Surjective ((Ideal.Quotient.mk y).comp ψ)))
  rw [← ringKrullDim_eq_of_ringEquiv eq, hht (y.comap ψ)]

private lemma formalFibre_smul_eq_zero [IsNoetherianRing O] (P : Ideal O) [P.IsPrime] (a : O)
    (ha : a ∉ P) (z : AdicCompletion (maximalIdeal O) O ⧸
      P.map (algebraMap O (AdicCompletion (maximalIdeal O) O)))
    (hz : Ideal.Quotient.mk _ (algebraMap O (AdicCompletion (maximalIdeal O) O) a) * z = 0) :
    z = 0 := by
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot (AdicCompletion (maximalIdeal O) O) P
  let g : (O ⧸ P) →ₗ[O] (O ⧸ P) := a • LinearMap.id
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
    have hw' : Ideal.Quotient.mk P (a * w) = 0 := by
      rw [map_mul, ← Ideal.Quotient.algebraMap_eq, ← Algebra.smul_def]
      exact hw
    rw [Ideal.Quotient.eq_zero_iff_mem] at hw' ⊢
    exact (Ideal.IsPrime.mem_or_mem inferInstance hw').resolve_left ha
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap
    (M := AdicCompletion (maximalIdeal O) O) g hg
  have key : ∀ d : AdicCompletion (maximalIdeal O) O,
      g.lTensor _ (e (Ideal.Quotient.mk _ d)) =
        e (Ideal.Quotient.mk _ (algebraMap O (AdicCompletion (maximalIdeal O) O) a * d)) := by
    intro d
    simp only [e, Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk, LinearMap.lTensor_tmul, g,
      LinearMap.smul_apply, LinearMap.id_apply]
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def]
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective z
  apply e.injective
  rw [map_zero]
  apply hinj
  rw [key, map_mul, hz, map_zero, map_zero]

private lemma formalFibre_noetherian [Fact p.Prime] [CharP k p] :
    CharP O p ∧ IsNoetherianRing O ∧ IsNoetherianRing (AdicCompletion (maximalIdeal O) O) := by
  have h1 : CharP O p := charP_of_injective_algebraMap (algebraMap k O).injective p
  have h2 : IsNoetherianRing O := Algebra.EssFiniteType.isNoetherianRing k O
  exact ⟨h1, h2, completion_isNoetherianRing O p⟩

private lemma formalFibre_isDomain [Fact p.Prime] [CharP k p] (P : Ideal O) [P.IsPrime]
    (y : Ideal (AdicCompletion (maximalIdeal O) O)) [y.IsPrime]
    (hy : y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P) :
    IsDomain (Localization.AtPrime y ⧸ P.map (algebraMap O (Localization.AtPrime y))) := by
  obtain ⟨c, n, h⟩ := formalFibre_fibre_regular (p := p) (k := k) P
  have hreg := (h y hy).1
  have : CharP (Localization.AtPrime y ⧸ P.map (algebraMap O (Localization.AtPrime y))) p :=
    charP_of_injective_algebraMap (algebraMap k _).injective p
  exact IsRegularLocalRing.isDomain_of_charP _ p

private lemma formalFibre_map_map (P : Ideal O) (y : Ideal (AdicCompletion (maximalIdeal O) O))
    [y.IsPrime] :
    P.map (algebraMap O (Localization.AtPrime y)) =
      (P.map (algebraMap O (AdicCompletion (maximalIdeal O) O))).map
        (algebraMap _ (Localization.AtPrime y)) := by
  rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]

private lemma formalFibre_assoc [Fact p.Prime] [CharP k p] (P : Ideal O) [P.IsPrime]
    (y : Ideal (AdicCompletion (maximalIdeal O) O)) [y.IsPrime]
    (hy : y ∈ associatedPrimes (AdicCompletion (maximalIdeal O) O)
      (AdicCompletion (maximalIdeal O) O ⧸
        P.map (algebraMap O (AdicCompletion (maximalIdeal O) O)))) :
    y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P ∧
      P.map (algebraMap O (Localization.AtPrime y)) = maximalIdeal (Localization.AtPrime y) ∧
      y ∈ (P.map (algebraMap O (AdicCompletion (maximalIdeal O) O))).minimalPrimes := by
  obtain ⟨_, hO, hD⟩ := formalFibre_noetherian (p := p) (k := k) (O := O)
  obtain ⟨-, z, hz⟩ := (isAssociatedPrime_iff).mp hy
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hmem : ∀ t, t ∈ y ↔ Ideal.Quotient.mk _ t * Ideal.Quotient.mk
      (P.map (algebraMap O (AdicCompletion (maximalIdeal O) O))) z = 0 := by
    intro t
    rw [hz, Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq]
  have hz0 : Ideal.Quotient.mk (P.map (algebraMap O (AdicCompletion (maximalIdeal O) O))) z ≠ 0 := by
    intro h0
    apply (inferInstance : y.IsPrime).ne_top
    rw [eq_top_iff]
    intro t _
    rw [hmem, h0, mul_zero]
  have hPy : P.map (algebraMap O (AdicCompletion (maximalIdeal O) O)) ≤ y := by
    intro t ht
    rw [hmem, Ideal.Quotient.eq_zero_iff_mem.mpr ht, zero_mul]
  have hcomap : y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P := by
    apply le_antisymm
    · intro a ha
      by_contra haP
      rw [Ideal.mem_comap, hmem] at ha
      exact hz0 (formalFibre_smul_eq_zero P a haP _ ha)
    · intro a ha
      exact hPy (Ideal.mem_map_of_mem _ ha)
  have hm : maximalIdeal (Localization.AtPrime y) =
      y.map (algebraMap _ (Localization.AtPrime y)) := Localization.AtPrime.map_eq_maximalIdeal.symm
  have hmax : P.map (algebraMap O (Localization.AtPrime y)) =
      maximalIdeal (Localization.AtPrime y) := by
    have hdom := formalFibre_isDomain (p := p) (k := k) P y hcomap
    rw [hm]
    apply le_antisymm
    · rw [formalFibre_map_map]
      exact Ideal.map_mono hPy
    · rw [Ideal.map_le_iff_le_comap]
      intro t ht
      rw [Ideal.mem_comap]

      have h1 : Ideal.Quotient.mk (P.map (algebraMap O (Localization.AtPrime y)))
          (algebraMap _ (Localization.AtPrime y) t) *
          Ideal.Quotient.mk (P.map (algebraMap O (Localization.AtPrime y)))
            (algebraMap _ (Localization.AtPrime y) z) = 0 := by
        rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, formalFibre_map_map]
        apply Ideal.mem_map_of_mem
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
        exact (hmem t).mp ht
      rcases mul_eq_zero.mp h1 with h | h
      · exact Ideal.Quotient.eq_zero_iff_mem.mp h
      · exfalso
        rw [Ideal.Quotient.eq_zero_iff_mem, formalFibre_map_map,
          IsLocalization.mem_map_algebraMap_iff y.primeCompl] at h
        obtain ⟨⟨⟨w, hw⟩, ⟨s, hs⟩⟩, hws⟩ := h
        simp only at hws
        rw [← map_mul, IsLocalization.eq_iff_exists y.primeCompl] at hws
        obtain ⟨⟨c, hc⟩, hc'⟩ := hws
        simp only at hc'
        have : (c * s) * z ∈ P.map (algebraMap O (AdicCompletion (maximalIdeal O) O)) := by
          have : c * (z * s) = c * w := hc'
          rw [show c * s * z = c * (z * s) by ring, this]
          exact Ideal.mul_mem_left _ _ hw
        have hcs : c * s ∈ y := by
          rw [hmem, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
          exact this
        rcases Ideal.IsPrime.mem_or_mem inferInstance hcs with h | h
        · exact hc h
        · exact hs h
  refine ⟨hcomap, hmax, ⟨inferInstance, hPy⟩, fun y' hy' hle => ?_⟩
  obtain ⟨hy'p, hPy'⟩ := hy'
  intro t ht
  have h1 : algebraMap _ (Localization.AtPrime y) t ∈
      y'.map (algebraMap _ (Localization.AtPrime y)) := by
    have h2 : algebraMap _ (Localization.AtPrime y) t ∈ maximalIdeal (Localization.AtPrime y) := by
      rw [hm]; exact Ideal.mem_map_of_mem _ ht
    rw [← hmax, formalFibre_map_map] at h2
    exact Ideal.map_mono hPy' h2
  have hdisj : Disjoint (y.primeCompl : Set (AdicCompletion (maximalIdeal O) O)) y' := by
    rw [Set.disjoint_left]
    intro s hs hs'
    exact hs (hle hs')
  have h3 := IsLocalization.under_map_of_isPrime_disjoint y.primeCompl (Localization.AtPrime y)
    hy'p hdisj
  rw [← h3]
  exact h1

private lemma formalFibre_cancel (c : ℕ) {a b : WithBot ℕ∞} (h : (c : WithBot ℕ∞) + a = c + b) :
    a = b := by
  by_cases ha : a = ⊥
  · have h1 : (c : WithBot ℕ∞) + b = ⊥ := by rw [← h, ha, WithBot.add_bot]
    rcases WithBot.add_eq_bot.mp h1 with h2 | h2
    · exact absurd h2 (WithBot.natCast_ne_bot c)
    · rw [ha, h2]
  by_cases hb : b = ⊥
  · have h1 : (c : WithBot ℕ∞) + a = ⊥ := by rw [h, hb, WithBot.add_bot]
    rcases WithBot.add_eq_bot.mp h1 with h2 | h2
    · exact absurd h2 (WithBot.natCast_ne_bot c)
    · exact absurd h2 ha
  obtain ⟨a', rfl⟩ := WithBot.ne_bot_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithBot.ne_bot_iff_exists.mp hb
  have h' : (c : ℕ∞) + a' = c + b' := by exact_mod_cast h
  congr 1
  induction a' using ENat.recTopCoe <;> induction b' using ENat.recTopCoe
  · rfl
  · rw [add_top] at h'
    exact absurd h' (by rw [← Nat.cast_add]; exact (ENat.natCast_ne_top _).symm)
  · rw [add_top] at h'
    exact absurd h' (by rw [← Nat.cast_add]; exact ENat.natCast_ne_top _)
  · rename_i a₀ b₀
    have h'' : c + a₀ = c + b₀ := by exact_mod_cast h'
    exact_mod_cast (by omega : a₀ = b₀)

private lemma formalFibre_ringKrullDim_quotient_le {A : Type*} [CommRing A] (I : Ideal A)
    (v : WithBot ℕ∞) (hv : ∀ y ∈ I.minimalPrimes, ringKrullDim (A ⧸ y) ≤ v) :
    ringKrullDim (A ⧸ I) ≤ v := by
  rw [ringKrullDim_quotient]
  unfold Order.krullDim
  refine iSup_le fun s => ?_
  obtain ⟨y, hy, hyle⟩ := Ideal.exists_minimalPrimes_le
    ((PrimeSpectrum.mem_zeroLocus _ _).mp (s 0).2 : (I : Set A) ⊆ (s 0).1.asIdeal)
  have hyprime : y.IsPrime := hy.1.1
  let s' : LTSeries (PrimeSpectrum.zeroLocus (R := A) (y : Set A)) :=
    { length := s.length
      toFun := fun i => ⟨(s i).1, (PrimeSpectrum.mem_zeroLocus _ _).mpr
        (le_trans hyle (s.monotone (Fin.zero_le i)))⟩
      step := fun i => s.step i }
  have h1 := Order.LTSeries.length_le_krullDim s'
  rw [← ringKrullDim_quotient] at h1
  exact le_trans h1 (hv y hy)

private lemma formalFibre_dim [Fact p.Prime] [CharP k p] (P : Ideal O) [P.IsPrime]
    (y : Ideal (AdicCompletion (maximalIdeal O) O)) [y.IsPrime]
    (hy : y ∈ associatedPrimes (AdicCompletion (maximalIdeal O) O)
      (AdicCompletion (maximalIdeal O) O ⧸
        P.map (algebraMap O (AdicCompletion (maximalIdeal O) O)))) :
    ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸ y) = ringKrullDim (O ⧸ P) := by
  obtain ⟨hcp, hO, hD⟩ := formalFibre_noetherian (p := p) (k := k) (O := O)
  obtain ⟨c, n, h⟩ := formalFibre_fibre_regular (p := p) (k := k) P
  have hval : ∀ (y' : Ideal (AdicCompletion (maximalIdeal O) O)) [y'.IsPrime],
      y' ∈ associatedPrimes (AdicCompletion (maximalIdeal O) O)
        (AdicCompletion (maximalIdeal O) O ⧸
          P.map (algebraMap O (AdicCompletion (maximalIdeal O) O))) →
      (c : WithBot ℕ∞) + ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸ y') = n := by
    intro y' _ hy'
    obtain ⟨hcomap, hmax, -⟩ := formalFibre_assoc (p := p) (k := k) P y' hy'
    have h1 := (h y' hcomap).2
    have h0 : ringKrullDim (Localization.AtPrime y' ⧸
        P.map (algebraMap O (Localization.AtPrime y'))) = 0 := by
      rw [hmax]
      exact ringKrullDim_eq_zero_of_isField
        ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp inferInstance)
    rw [h0, zero_add] at h1
    exact h1
  have hPy : P.map (algebraMap O (AdicCompletion (maximalIdeal O) O)) ≤ y :=
    (formalFibre_assoc (p := p) (k := k) P y hy).2.2.1.2
  have hle : ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸
      P.map (algebraMap O (AdicCompletion (maximalIdeal O) O))) ≤
        ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸ y) := by
    refine formalFibre_ringKrullDim_quotient_le _ _ fun y' hy' => ?_
    have : y'.IsPrime := hy'.1.1
    have hass : y' ∈ associatedPrimes (AdicCompletion (maximalIdeal O) O)
        (AdicCompletion (maximalIdeal O) O ⧸
          P.map (algebraMap O (AdicCompletion (maximalIdeal O) O))) := by
      apply Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
      rwa [Ideal.annihilator_quotient]
    exact (formalFibre_cancel c ((hval y' hass).trans (hval y hy).symm)).le
  have hge : ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸ y) ≤
      ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸
        P.map (algebraMap O (AdicCompletion (maximalIdeal O) O))) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hPy) (Ideal.Quotient.factor_surjective hPy)
  rw [le_antisymm hge hle]

  have : Nontrivial (O ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top inferInstance)
  have : IsLocalRing (O ⧸ P) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have : CharP (O ⧸ P) p := charP_of_injective_algebraMap (algebraMap k (O ⧸ P)).injective p
  have hK : (maximalIdeal O).map (Ideal.Quotient.mk P) = maximalIdeal (O ⧸ P) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨E, -⟩ := completionQuotient_exists_ringEquiv (Ideal.Quotient.mk P)
    Ideal.Quotient.mk_surjective (maximalIdeal O) (maximalIdeal (O ⧸ P)) hK
  rw [Ideal.mk_ker] at E
  rw [ringKrullDim_eq_of_ringEquiv E, completion_ringKrullDim (O ⧸ P) p]

set_option maxHeartbeats 800000 in

private lemma formalFibre_iso {m : ℕ} {q : Ideal (MvPolynomial (Fin m) k)} [q.IsPrime]
    (φ : Localization.AtPrime q →+* O)
    (ψ : AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q) →+*
      AdicCompletion (maximalIdeal O) O)
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    (hker : RingHom.ker ψ = (RingHom.ker φ).map (algebraMap (Localization.AtPrime q)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))))
    (hcompat : ∀ x, ψ (algebraMap (Localization.AtPrime q)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)) x) =
        algebraMap O (AdicCompletion (maximalIdeal O) O) (φ x))
    (f : MvPolynomial (Fin m) k →+* O)
    (hfdef : f = φ.comp (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime q)))
    (P : Ideal O) [P.IsPrime] (y : Ideal (AdicCompletion (maximalIdeal O) O)) [y.IsPrime]
    (hy : y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P) :
    (y.comap ψ).comap (algebraMap (MvPolynomial (Fin m) k)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) =
        P.comap f ∧
    ∃ e : (Localization.AtPrime (y.comap ψ) ⧸
        (P.comap f).map (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime (y.comap ψ)))) ≃+*
        (Localization.AtPrime y ⧸ P.map (algebraMap O (Localization.AtPrime y))),
      ∀ t, e (Ideal.Quotient.mk _ (algebraMap (MvPolynomial (Fin m) k)
        (Localization.AtPrime (y.comap ψ)) t)) =
        Ideal.Quotient.mk _ (algebraMap O (Localization.AtPrime y) (f t)) := by
  have hψf : ∀ t, ψ (algebraMap (MvPolynomial (Fin m) k)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)) t) =
      algebraMap O (AdicCompletion (maximalIdeal O) O) (f t) := by
    intro t
    rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin m) k) (Localization.AtPrime q), hcompat,
      hfdef, RingHom.comp_apply]
  have hYr : (y.comap ψ).comap (algebraMap (MvPolynomial (Fin m) k)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) =
        P.comap f := by
    ext t
    rw [Ideal.mem_comap, Ideal.mem_comap, hψf, ← Ideal.mem_comap, hy, Ideal.mem_comap]
  refine ⟨hYr, ?_⟩

  have hJ : RingHom.ker φ ≤ (P.comap f).map (algebraMap (MvPolynomial (Fin m) k)
      (Localization.AtPrime q)) := by
    intro x hx
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl x
    rw [RingHom.mem_ker] at hx
    rw [IsLocalization.mem_map_algebraMap_iff q.primeCompl]
    refine ⟨⟨⟨t, ?_⟩, s⟩, IsLocalization.mk'_spec _ _ _⟩
    rw [Ideal.mem_comap, hfdef, RingHom.comp_apply, ← IsLocalization.mk'_spec
      (Localization.AtPrime q) t s, map_mul, hx, zero_mul]
    exact zero_mem _
  have hkerle : RingHom.ker ψ ≤ (P.comap f).map (algebraMap (MvPolynomial (Fin m) k)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) := by
    rw [hker, IsScalarTower.algebraMap_eq (MvPolynomial (Fin m) k) (Localization.AtPrime q)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)),
      ← Ideal.map_map]
    exact Ideal.map_mono hJ

  have hfP : (P.comap f).map f = P := by
    apply le_antisymm Ideal.map_comap_le
    intro z hz
    obtain ⟨w, rfl⟩ := hφ z
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl w
    have hs : IsUnit (φ (algebraMap _ (Localization.AtPrime q) (s : MvPolynomial (Fin m) k))) :=
      (IsLocalization.map_units (Localization.AtPrime q) s).map φ
    have ht : f t = φ (IsLocalization.mk' (Localization.AtPrime q) t s) *
        φ (algebraMap _ (Localization.AtPrime q) (s : MvPolynomial (Fin m) k)) := by
      rw [hfdef, RingHom.comp_apply, ← map_mul, IsLocalization.mk'_spec]
    have htP : t ∈ P.comap f := by
      rw [Ideal.mem_comap, ht]; exact Ideal.mul_mem_right _ _ hz
    obtain ⟨u, hu⟩ := hs
    have : φ (IsLocalization.mk' (Localization.AtPrime q) t s) = f t * ↑u⁻¹ := by
      rw [ht, ← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ htP)
  have hI1 : ((P.comap f).map (algebraMap (MvPolynomial (Fin m) k)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)))).map
        (algebraMap _ (Localization.AtPrime (y.comap ψ))) =
      (P.comap f).map (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime (y.comap ψ))) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hI2 : (((P.comap f).map (algebraMap (MvPolynomial (Fin m) k)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)))).map ψ).map
        (algebraMap _ (Localization.AtPrime y)) = P.map (algebraMap O (Localization.AtPrime y)) := by
    have hcomp : ψ.comp (algebraMap (MvPolynomial (Fin m) k)
        (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) =
        (algebraMap O (AdicCompletion (maximalIdeal O) O)).comp f := RingHom.ext hψf
    rw [Ideal.map_map (algebraMap (MvPolynomial (Fin m) k)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) ψ, hcomp,
      ← Ideal.map_map f, hfP, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  obtain ⟨e, he⟩ := formalFibreTransfer_equiv' ψ hψ y _ hkerle _ _ hI1 hI2
  refine ⟨e, fun t => ?_⟩
  have h1 : algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime (y.comap ψ)) t =
      algebraMap (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)) (Localization.AtPrime (y.comap ψ))
        (algebraMap (MvPolynomial (Fin m) k) (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)) t) :=
    IsScalarTower.algebraMap_apply _ _ _ _
  have h2 : algebraMap (AdicCompletion (maximalIdeal O) O) (Localization.AtPrime y)
      (ψ (algebraMap (MvPolynomial (Fin m) k) (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)) t)) =
      algebraMap O (Localization.AtPrime y) (f t) := by
    rw [hψf, ← IsScalarTower.algebraMap_apply]
  exact (congrArg e (congrArg _ h1)).trans ((he _).trans (congrArg _ h2))

private lemma formalFibre_isPBasis_ringEquiv [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {ι : Type*} {b : ι → R} (hb : IsPBasis p b) : IsPBasis p (e ∘ b) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine ⟨PBasis.isPIndependent_of_injective hp (e.symm : S →+* R) e.symm.injective ?_, fun x => ?_⟩
  · have : (e.symm : S →+* R) ∘ (e ∘ b) = b := by funext i; simp
    rw [this]; exact hb.isPIndependent
  · obtain ⟨a, ha, hx⟩ := hb.isPGenerating (e.symm x)
    refine ⟨a.mapRange e (map_zero e), fun μ hμ => ha μ (Finsupp.support_mapRange hμ), ?_⟩
    have := PBasis.map_combination hp (e : R →+* S) b a
    rw [hx] at this
    simpa using this.symm

private lemma formalFibre_injective [Fact p.Prime] {K : Type*} [Field K] [CharP K p] {ι : Type*}
    {b : ι → K} (hb : IsPIndependent p b) : Function.Injective b := by
  classical
  intro i j hij
  by_contra hne
  have hp := (Fact.out : p.Prime).one_lt
  have hr : ∀ l : ι, ∀ μ ∈ (Finsupp.single (Finsupp.single l 1) (1 : K)).support,
      PBasis.IsRestricted p μ := by
    intro l μ hμ
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hμ)]
    intro i'
    simp only [Finsupp.single_apply]
    split_ifs <;> omega
  have heq := hb.eq_of_combination_eq (hr i) (hr j) (by
    rw [PBasis.combination_single (by omega), PBasis.combination_single (by omega), one_pow,
      one_mul, one_mul, PBasis.monomial, PBasis.monomial, Finsupp.prod_single_index (by simp),
      Finsupp.prod_single_index (by simp), pow_one, pow_one, hij])
  have := congrArg (fun a => a (Finsupp.single i 1)) heq
  simp only [Finsupp.single_eq_same] at this
  rw [Finsupp.single_apply, if_neg (fun h => hne (Finsupp.single_left_injective one_ne_zero h).symm)]
    at this
  exact one_ne_zero this

private lemma formalFibre_transport {S T : Type*} [CommRing S] [CommRing T] (e : S ≃+* T)
    {ι κ : Type*} [DecidableEq κ] (σ : κ ≃ ι) (δ : ι → S →+ S)
    (hδl : ∀ i a c, δ i (a * c) = a * δ i c + c * δ i a) (x : ι → S)
    (hδ1 : ∀ i, δ i (x i) = 1) (hδ0 : ∀ i j, j ≠ i → δ i (x j) = 0) (z : κ → T)
    (hz : ∀ j, e (x (σ j)) = z j) :
    ∃ δ' : κ → (T →+ T), (∀ i a c, δ' i (a * c) = a * δ' i c + c * δ' i a) ∧
      ∀ i j, δ' i (z j) = if j = i then 1 else 0 := by
  refine ⟨fun i => (e.toRingHom.toAddMonoidHom.comp (δ (σ i))).comp e.symm.toRingHom.toAddMonoidHom,
    fun i a c => ?_, fun i j => ?_⟩
  · simp only [AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_coe, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, map_mul, hδl,
      map_add, RingEquiv.apply_symm_apply]
  · simp only [AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_coe, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [← hz, RingEquiv.symm_apply_apply]
    by_cases hji : j = i
    · subst hji; rw [hδ1, map_one, if_pos rfl]
    · rw [hδ0 _ _ (fun h => hji (σ.injective h)), map_zero, if_neg hji]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
open scoped Classical in

private lemma formalFibre_fibre_derivations [Fact p.Prime] [CharP k p] (P : Ideal O) [P.IsPrime] :
    ∃ Bs : Set O, IsPBasis p (fun i : Bs => algebraMap O P.ResidueField (i : O)) ∧
      ∀ (y : Ideal (AdicCompletion (maximalIdeal O) O)) [y.IsPrime],
        y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P →
        ∃ δ : Bs → (Localization.AtPrime y ⧸ P.map (algebraMap O (Localization.AtPrime y)) →+
            Localization.AtPrime y ⧸ P.map (algebraMap O (Localization.AtPrime y))),
          (∀ i a c, δ i (a * c) = a * δ i c + c * δ i a) ∧
          ∀ i j : Bs, δ i (Ideal.Quotient.mk _ (algebraMap O (Localization.AtPrime y) (j : O))) =
            if j = i then 1 else 0 := by
  obtain ⟨B, hB, m, q, hq, φ, ψ, hφ, hψ, hker, hcompat⟩ := formalFibre_setup (p := p) (k := k) (O := O)
  obtain ⟨f, hfdef⟩ : ∃ f : MvPolynomial (Fin m) k →+* O,
      f = φ.comp (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime q)) := ⟨_, rfl⟩
  have hr : (P.comap f).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨B₁, hpb, hcore⟩ := formalFibreCore_isRegularLocalRing hB m q (P.comap f)
  have hS : f.SurjectiveOnStalks := by
    rw [hfdef]
    exact (RingHom.surjectiveOnStalks_of_surjective hφ).comp
      (RingHom.surjectiveOnStalks_of_isLocalization q.primeCompl _)
  have hg := hS.residueFieldMap_bijective (P.comap f) P rfl
  let eK := RingEquiv.ofBijective _ hg
  have : CharP P.ResidueField p := charP_of_injective_algebraMap (algebraMap k _).injective p
  obtain ⟨β, hβdef⟩ : ∃ β : {j // j ∉ B₁} → O,
      β = fun j : {j // j ∉ B₁} => f (Sum.elim (fun i : B => MvPolynomial.C (i : k))
        MvPolynomial.X j.1) :=
    ⟨_, rfl⟩
  have hβpb : IsPBasis p (fun j => algebraMap O P.ResidueField (β j)) := by
    have h1 := formalFibre_isPBasis_ringEquiv eK hpb
    convert h1 using 1
    funext j
    simp only [Function.comp_apply, eK, RingEquiv.ofBijective_apply, hβdef,
      Ideal.ResidueField.map_algebraMap]
  have hβinj : Function.Injective β := fun i j h =>
    formalFibre_injective hβpb.isPIndependent (by simp only [h])
  let eβ := Equiv.ofInjective β hβinj
  refine ⟨Set.range β, ?_, fun y _ hy => ?_⟩
  · have h1 := hβpb.comp_equiv eβ.symm
    convert h1 using 1
    funext i
    simp only [Function.comp_apply, eβ, Equiv.apply_ofInjective_symm]
  · obtain ⟨hYr, e, he⟩ := formalFibre_iso φ ψ hφ hψ hker hcompat f hfdef P y hy
    obtain ⟨-, -, δ, hδl, hδ⟩ := hcore (y.comap ψ) hYr
    refine formalFibre_transport e eβ.symm δ hδl _ (fun i => by rw [hδ i i, if_pos rfl])
      (fun i j hji => by rw [hδ i j, if_neg hji]) _ (fun j => ?_)
    rw [he]
    congr 2
    have hb' := congrFun hβdef (eβ.symm j)
    rw [← hb']
    exact Equiv.apply_ofInjective_symm hβinj j

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in

private lemma formalFibre_separable [Fact p.Prime] [CharP k p] (P : Ideal O) [P.IsPrime]
    (y : Ideal (AdicCompletion (maximalIdeal O) O)) [y.IsPrime]
    (hy : y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P)
    (hmax : P.map (algebraMap O (Localization.AtPrime y)) = maximalIdeal (Localization.AtPrime y)) :
    ∃ j : FractionRing (O ⧸ P) →+* FractionRing (AdicCompletion (maximalIdeal O) O ⧸ y),
      IsPSeparable p j ∧
      j.comp (algebraMap (O ⧸ P) (FractionRing (O ⧸ P))) =
        (algebraMap (AdicCompletion (maximalIdeal O) O ⧸ y)
          (FractionRing (AdicCompletion (maximalIdeal O) O ⧸ y))).comp
          (Ideal.quotientMap y (algebraMap O (AdicCompletion (maximalIdeal O) O)) hy.ge) := by
  classical
  have hqm : Function.Injective
      (Ideal.quotientMap y (algebraMap O (AdicCompletion (maximalIdeal O) O)) hy.ge) :=
    Ideal.quotientMap_injective' hy.le
  have hg : Function.Injective ((algebraMap (AdicCompletion (maximalIdeal O) O ⧸ y)
      (FractionRing (AdicCompletion (maximalIdeal O) O ⧸ y))).comp
        (Ideal.quotientMap y (algebraMap O (AdicCompletion (maximalIdeal O) O)) hy.ge)) :=
    (IsFractionRing.injective _ _).comp hqm
  have hu : ∀ z : nonZeroDivisors (O ⧸ P), IsUnit (((algebraMap (AdicCompletion (maximalIdeal O) O ⧸ y)
      (FractionRing (AdicCompletion (maximalIdeal O) O ⧸ y))).comp
        (Ideal.quotientMap y (algebraMap O (AdicCompletion (maximalIdeal O) O)) hy.ge)) z) := by
    intro z
    apply IsUnit.mk0
    rw [ne_eq, ← map_zero ((algebraMap (AdicCompletion (maximalIdeal O) O ⧸ y)
      (FractionRing (AdicCompletion (maximalIdeal O) O ⧸ y))).comp
        (Ideal.quotientMap y (algebraMap O (AdicCompletion (maximalIdeal O) O)) hy.ge))]
    exact fun h => nonZeroDivisors.coe_ne_zero z (hg h)
  obtain ⟨J, hJ⟩ : ∃ J : FractionRing (O ⧸ P) →+* FractionRing (AdicCompletion (maximalIdeal O) O ⧸ y),
      J = IsLocalization.lift (M := nonZeroDivisors (O ⧸ P)) (S := FractionRing (O ⧸ P)) hu :=
    ⟨_, rfl⟩
  have hJcomp : J.comp (algebraMap (O ⧸ P) (FractionRing (O ⧸ P))) =
      (algebraMap (AdicCompletion (maximalIdeal O) O ⧸ y)
        (FractionRing (AdicCompletion (maximalIdeal O) O ⧸ y))).comp
        (Ideal.quotientMap y (algebraMap O (AdicCompletion (maximalIdeal O) O)) hy.ge) := by
    rw [hJ, IsLocalization.lift_comp]
  refine ⟨J, ?_, hJcomp⟩
  have cO : CharP (FractionRing (O ⧸ P)) p :=
    charP_of_injective_algebraMap (algebraMap k _).injective p
  have cD : CharP (FractionRing (AdicCompletion (maximalIdeal O) O ⧸ y)) p :=
    charP_of_injective_algebraMap (algebraMap k _).injective p
  have cK : CharP P.ResidueField p := charP_of_injective_algebraMap (algebraMap k _).injective p
  rw [isPSeparable_iff_exists_isPBasis]
  obtain ⟨Bs, hpb, hder⟩ := formalFibre_fibre_derivations (p := p) (k := k) P
  obtain ⟨δ, hδl, hδ⟩ := hder y hy
  let eK := (FractionRing.algEquiv (O ⧸ P) P.ResidueField).symm.toRingEquiv
  obtain ⟨β, hβdef⟩ : ∃ β : Bs → FractionRing (O ⧸ P),
      β = fun i : Bs => algebraMap (O ⧸ P) (FractionRing (O ⧸ P)) (Ideal.Quotient.mk P (i : O)) :=
    ⟨_, rfl⟩
  have hβ : ∀ i, β i = eK (algebraMap O P.ResidueField i) := by
    intro i
    rw [hβdef, IsScalarTower.algebraMap_apply O (O ⧸ P) P.ResidueField]
    exact ((FractionRing.algEquiv (O ⧸ P) P.ResidueField).symm.commutes _).symm
  have hβpb : IsPBasis p β := by
    have h1 := formalFibre_isPBasis_ringEquiv eK hpb
    rw [show β = eK ∘ (fun i : Bs => algebraMap O P.ResidueField (i : O)) from funext hβ]
    exact h1
  have hβinj := formalFibre_injective hβpb.isPIndependent
  let eβ := Equiv.ofInjective β hβinj
  refine ⟨Set.range β, ?_, ?_⟩
  · have h1 := hβpb.comp_equiv eβ.symm
    convert h1 using 1
    all_goals first
      | rfl
      | (funext i; exact (Equiv.apply_ofInjective_symm hβinj i).symm)
  ·
    let eS : (Localization.AtPrime y ⧸ P.map (algebraMap O (Localization.AtPrime y))) ≃+*
        FractionRing (AdicCompletion (maximalIdeal O) O ⧸ y) :=
      ((Ideal.quotEquivOfEq hmax).trans (RingEquiv.refl (IsLocalRing.ResidueField
        (Localization.AtPrime y)))).trans
        (FractionRing.algEquiv (AdicCompletion (maximalIdeal O) O ⧸ y) y.ResidueField).symm.toRingEquiv
    have hz : ∀ i : Bs, eS (Ideal.Quotient.mk _ (algebraMap O (Localization.AtPrime y) (i : O))) =
        J (β i) := by
      intro i
      rw [hβdef]
      simp only
      rw [← RingHom.comp_apply J, hJcomp, RingHom.comp_apply, Ideal.quotientMap_mk]
      have e1 : eS (Ideal.Quotient.mk _ (algebraMap O (Localization.AtPrime y) (i : O))) =
          (FractionRing.algEquiv (AdicCompletion (maximalIdeal O) O ⧸ y) y.ResidueField).symm
            (residue (Localization.AtPrime y) (algebraMap O (Localization.AtPrime y) (i : O))) := rfl
      have e2 : residue (Localization.AtPrime y) (algebraMap O (Localization.AtPrime y) (i : O)) =
          algebraMap (AdicCompletion (maximalIdeal O) O ⧸ y) y.ResidueField
            (Ideal.Quotient.mk y (algebraMap O (AdicCompletion (maximalIdeal O) O) (i : O))) := by
        rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply (AdicCompletion (maximalIdeal O) O) (AdicCompletion (maximalIdeal O) O ⧸ y)
          y.ResidueField, IsScalarTower.algebraMap_apply (AdicCompletion (maximalIdeal O) O) (Localization.AtPrime y)
          y.ResidueField, IsLocalRing.ResidueField.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply O (AdicCompletion (maximalIdeal O) O) (Localization.AtPrime y)]
      rw [e1, e2]
      exact AlgEquiv.commutes _ _
    obtain ⟨δ', hδ'l, hδ'⟩ := formalFibre_transport eS (Equiv.refl Bs) δ hδl
      (fun i : Bs => Ideal.Quotient.mk (P.map (algebraMap O (Localization.AtPrime y)))
        (algebraMap O (Localization.AtPrime y) (i : O)))
      (fun i => by rw [hδ i i, if_pos rfl]) (fun i j hji => by rw [hδ i j, if_neg hji])
      (fun i => J (β i)) hz
    have hF := isPIndependent_of_dualDerivations (p := p) _ δ' hδ'l hδ'
    exact IsPIndependent.comp_equiv eβ hF

theorem formalFibre_isRegularLocalRing [Fact p.Prime] [CharP k p] (P : Ideal O) [P.IsPrime]
    (y : Ideal (AdicCompletion (maximalIdeal O) O)) [y.IsPrime]
    (hy : y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P) :
    IsRegularLocalRing (Localization.AtPrime y ⧸ P.map (algebraMap O (Localization.AtPrime y))) := by
  obtain ⟨c, n, h⟩ := formalFibre_fibre_regular (p := p) (k := k) P
  exact (h y hy).1

theorem formalFibre_isReduced [Fact p.Prime] [CharP k p] (P : Ideal O) [P.IsPrime] :
    IsReduced (AdicCompletion (maximalIdeal O) O ⧸
      P.map (algebraMap O (AdicCompletion (maximalIdeal O) O))) := by
  obtain ⟨_, hO, hD⟩ := formalFibre_noetherian (p := p) (k := k) (O := O)
  refine ⟨fun z hz => ?_⟩
  by_contra hz0
  obtain ⟨y, hy, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing
    (AdicCompletion (maximalIdeal O) O) z hz0
  have : y.IsPrime := hy.isPrime
  obtain ⟨hcomap, -, -⟩ := formalFibre_assoc (p := p) (k := k) P y hy
  have hdom := formalFibre_isDomain (p := p) (k := k) P y hcomap
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hnil : IsNilpotent (Ideal.Quotient.mk (P.map (algebraMap O (Localization.AtPrime y)))
      (algebraMap _ (Localization.AtPrime y) w)) := by
    obtain ⟨n, hn⟩ := hz
    refine ⟨n, ?_⟩
    rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, formalFibre_map_map]
    apply Ideal.mem_map_of_mem
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]
    exact hn
  have h0 := hnil.eq_zero
  rw [Ideal.Quotient.eq_zero_iff_mem, formalFibre_map_map,
    IsLocalization.mem_map_algebraMap_iff y.primeCompl] at h0
  obtain ⟨⟨⟨v, hv⟩, ⟨s, hs⟩⟩, hvs⟩ := h0
  simp only at hvs
  rw [← map_mul, IsLocalization.eq_iff_exists y.primeCompl] at hvs
  obtain ⟨⟨c, hc⟩, hc'⟩ := hvs
  simp only at hc'
  have hcs : c * s ∈ y := by
    apply hle
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    have : c * (w * s) = c * v := hc'
    rw [show c * s * w = c * (w * s) by ring, this]
    exact Ideal.mul_mem_left _ _ hv
  rcases Ideal.IsPrime.mem_or_mem inferInstance hcs with h | h
  · exact hc h
  · exact hs h

theorem formalFibre_associatedPrimes [Fact p.Prime] [CharP k p] (P : Ideal O) [P.IsPrime]
    (y : Ideal (AdicCompletion (maximalIdeal O) O))
    (hy : y ∈ associatedPrimes (AdicCompletion (maximalIdeal O) O)
      (AdicCompletion (maximalIdeal O) O ⧸
        P.map (algebraMap O (AdicCompletion (maximalIdeal O) O)))) :
    y ∈ (P.map (algebraMap O (AdicCompletion (maximalIdeal O) O))).minimalPrimes ∧
      y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P ∧
      ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸ y) = ringKrullDim (O ⧸ P) := by
  have : y.IsPrime := hy.isPrime
  obtain ⟨hcomap, -, hmin⟩ := formalFibre_assoc (p := p) (k := k) P y hy
  exact ⟨hmin, hcomap, formalFibre_dim (p := p) (k := k) P y hy⟩

theorem formalFibre_minimalPrime [Fact p.Prime] [CharP k p] (P : Ideal O) [P.IsPrime]
    (y : Ideal (AdicCompletion (maximalIdeal O) O)) [y.IsPrime]
    (hmin : y ∈ (P.map (algebraMap O (AdicCompletion (maximalIdeal O) O))).minimalPrimes)
    (hy : y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P) :
    P.map (algebraMap O (Localization.AtPrime y)) = maximalIdeal (Localization.AtPrime y) ∧
      ∃ j : FractionRing (O ⧸ P) →+* FractionRing (AdicCompletion (maximalIdeal O) O ⧸ y),
        IsPSeparable p j ∧
        j.comp (algebraMap (O ⧸ P) (FractionRing (O ⧸ P))) =
          (algebraMap (AdicCompletion (maximalIdeal O) O ⧸ y)
            (FractionRing (AdicCompletion (maximalIdeal O) O ⧸ y))).comp
            (Ideal.quotientMap y (algebraMap O (AdicCompletion (maximalIdeal O) O)) hy.ge) := by
  obtain ⟨_, hO, hD⟩ := formalFibre_noetherian (p := p) (k := k) (O := O)
  have hass : y ∈ associatedPrimes (AdicCompletion (maximalIdeal O) O)
      (AdicCompletion (maximalIdeal O) O ⧸
        P.map (algebraMap O (AdicCompletion (maximalIdeal O) O))) := by
    apply Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
    rwa [Ideal.annihilator_quotient]
  obtain ⟨-, hmax, -⟩ := formalFibre_assoc (p := p) (k := k) P y hass
  exact ⟨hmax, formalFibre_separable (p := p) (k := k) P y hy hmax⟩

open scoped Classical in

theorem formalFibre_fs [Fact p.Prime] [CharP k p] (P : Ideal O) [P.IsPrime]
    (y : Ideal (AdicCompletion (maximalIdeal O) O)) [y.IsPrime]
    (hy : y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P) :
    (Localization.localRingHom P y (algebraMap O (AdicCompletion (maximalIdeal O) O)) hy.symm).Flat ∧
    IsRegularLocalRing (Localization.AtPrime y ⧸ (maximalIdeal (Localization.AtPrime P)).map
      (Localization.localRingHom P y (algebraMap O (AdicCompletion (maximalIdeal O) O)) hy.symm)) ∧
    ∃ B : Set (Localization.AtPrime P),
      IsPBasis p (fun i : B => residue (Localization.AtPrime P) (i : Localization.AtPrime P)) ∧
      ∃ d : B → Derivation ℤ
          (Localization.AtPrime y ⧸ (maximalIdeal (Localization.AtPrime P)).map
            (Localization.localRingHom P y (algebraMap O (AdicCompletion (maximalIdeal O) O)) hy.symm))
          (Localization.AtPrime y ⧸ (maximalIdeal (Localization.AtPrime P)).map
            (Localization.localRingHom P y (algebraMap O (AdicCompletion (maximalIdeal O) O)) hy.symm)),
        ∀ i j : B, d i (Ideal.Quotient.mk _
          (Localization.localRingHom P y (algebraMap O (AdicCompletion (maximalIdeal O) O)) hy.symm
            (j : Localization.AtPrime P))) = if j = i then 1 else 0 := by
  obtain ⟨_, hO, hD⟩ := formalFibre_noetherian (p := p) (k := k) (O := O)
  have hflat : (algebraMap O (AdicCompletion (maximalIdeal O) O)).Flat :=
    RingHom.flat_algebraMap_iff.mpr (formalFibre_flat k)
  have hL : ∀ o : O, Localization.localRingHom P y (algebraMap O (AdicCompletion (maximalIdeal O) O))
      hy.symm (algebraMap O (Localization.AtPrime P) o) = algebraMap O (Localization.AtPrime y) o := by
    intro o
    rw [Localization.localRingHom_to_map, ← IsScalarTower.algebraMap_apply]
  have hm : maximalIdeal (Localization.AtPrime P) = P.map (algebraMap O (Localization.AtPrime P)) :=
    Localization.AtPrime.map_eq_maximalIdeal.symm
  have hI : (maximalIdeal (Localization.AtPrime P)).map (Localization.localRingHom P y
      (algebraMap O (AdicCompletion (maximalIdeal O) O)) hy.symm) =
      P.map (algebraMap O (Localization.AtPrime y)) := by
    rw [hm, Ideal.map_map]
    congr 1
    exact RingHom.ext hL
  refine ⟨RingHom.Flat.localRingHom hflat y P hy.symm, ?_, ?_⟩
  · rw [hI]
    obtain ⟨c, n, h⟩ := formalFibre_fibre_regular (p := p) (k := k) P
    exact (h y hy).1
  · rw [hI]
    obtain ⟨Bs, hpb, hder⟩ := formalFibre_fibre_derivations (p := p) (k := k) P
    obtain ⟨δ, hδl, hδ⟩ := hder y hy
    have : CharP P.ResidueField p := charP_of_injective_algebraMap (algebraMap k _).injective p
    have hres : ∀ o : O, algebraMap O P.ResidueField o =
        residue (Localization.AtPrime P) (algebraMap O (Localization.AtPrime P) o) := by
      intro o
      rw [IsScalarTower.algebraMap_apply O (Localization.AtPrime P) P.ResidueField,
        IsLocalRing.ResidueField.algebraMap_eq]
    have hinjBs : Function.Injective
        (fun i : Bs => algebraMap O (Localization.AtPrime P) (i : O)) := by
      intro i j h
      apply formalFibre_injective hpb.isPIndependent
      simp only [hres]
      exact congrArg _ h
    let g : Bs → (algebraMap O (Localization.AtPrime P)) '' Bs :=
      fun i => ⟨algebraMap _ _ (i : O), i, i.2, rfl⟩
    have hg : Function.Bijective g :=
      ⟨fun i j h => hinjBs (congrArg Subtype.val h), fun ⟨_, i, hi, hix⟩ => ⟨⟨i, hi⟩, by
        simp only [g]; congr⟩⟩
    let eqv := Equiv.ofBijective g hg
    have hval : ∀ i : (algebraMap O (Localization.AtPrime P)) '' Bs,
        (i : Localization.AtPrime P) = algebraMap O _ ((eqv.symm i : Bs) : O) := by
      intro i
      exact (congrArg Subtype.val (eqv.apply_symm_apply i)).symm
    refine ⟨(algebraMap O (Localization.AtPrime P)) '' Bs, ?_, ?_⟩
    · have h1 := hpb.comp_equiv eqv.symm
      convert h1 using 1
      funext i
      simp only [Function.comp_apply]
      rw [hval i, hres]
    · refine ⟨fun i =>
        { toFun := δ (eqv.symm i)
          map_add' := map_add _
          map_smul' := fun c x => by
            have h1 : δ (eqv.symm i) 1 = 0 := by
              have h := hδl (eqv.symm i) 1 1
              simp only [mul_one, one_mul] at h
              simpa using h
            have h2 : δ (eqv.symm i) (c : Localization.AtPrime y ⧸
                P.map (algebraMap O (Localization.AtPrime y))) = 0 := by
              rw [← zsmul_one, map_zsmul, h1, smul_zero]
            rw [RingHom.id_apply, Algebra.smul_def, hδl, eq_intCast (algebraMap ℤ (Localization.AtPrime y ⧸
                P.map (algebraMap O (Localization.AtPrime y)))) c, h2,
              mul_zero, add_zero, zsmul_eq_mul]
          map_one_eq_zero' := by
            have h := hδl (eqv.symm i) 1 1
            simp only [mul_one, one_mul] at h
            simpa using h
          leibniz' := fun a c => by
            simp only [smul_eq_mul]
            exact hδl _ a c }, fun i j => ?_⟩
      change δ (eqv.symm i) (Ideal.Quotient.mk _ (Localization.localRingHom P y
        (algebraMap O (AdicCompletion (maximalIdeal O) O)) hy.symm (j : Localization.AtPrime P))) = _
      rw [hval j, hL, hδ]
      by_cases hji : j = i
      · subst hji; simp
      · rw [if_neg (fun h => hji (eqv.symm.injective h)), if_neg hji]

end LargeCharacteristic

end
