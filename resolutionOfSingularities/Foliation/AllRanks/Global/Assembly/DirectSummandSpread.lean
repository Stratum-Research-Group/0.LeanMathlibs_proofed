import Mathlib
import Foliation.Statement.AnyRankReduction
import Foliation.AllRanks.Local.GoodLocus.DerivationExtensionLocalization

universe u

namespace Foliation.AllRanks.Global.Assembly

open IsLocalRing Statement Local.GoodLocus

section Ext

variable {k B : Type u} [Field k] [CommRing B] [IsDomain B] [Algebra k B] (p : Ideal B) [p.IsPrime]

instance instFormallyEtaleLocalizationAtPrime : Algebra.FormallyEtale B (Localization.AtPrime p) :=
  Algebra.FormallyEtale.of_isLocalization p.primeCompl

noncomputable def derivationLocalizationExtension (θ : Derivation k B B) : Derivation k (Localization.AtPrime p) (Localization.AtPrime p) :=
  Classical.choose (exists_isExtensionOf (k := k) (T := Localization.AtPrime p) θ)

theorem derivationLocalizationExtension_isExtensionOf (θ : Derivation k B B) : IsExtensionOf (derivationLocalizationExtension p θ) θ :=
  Classical.choose_spec (exists_isExtensionOf (k := k) (T := Localization.AtPrime p) θ)

theorem derivationLocalizationExtension_eq_of_isExtensionOf {θ' : Derivation k (Localization.AtPrime p) (Localization.AtPrime p)} {θ : Derivation k B B}
    (h : IsExtensionOf θ' θ) : derivationLocalizationExtension p θ = θ' :=
  isExtensionOf_unique (derivationLocalizationExtension_isExtensionOf p θ) h

theorem localization_algebraMap_injective : Function.Injective (algebraMap B (Localization.AtPrime p)) :=
  IsLocalization.injective (M := p.primeCompl) (Localization.AtPrime p)
    (Ideal.primeCompl_le_nonZeroDivisors p)

theorem isExtensionOf_localization_injective {θ' : Derivation k (Localization.AtPrime p) (Localization.AtPrime p)} {θ η : Derivation k B B}
    (h1 : IsExtensionOf θ' θ) (h2 : IsExtensionOf θ' η) : θ = η := by
  ext b
  apply localization_algebraMap_injective p
  rw [← h1 b, ← h2 b]

noncomputable def derivationLocalizationExtensionLinear :
    Derivation k B B →ₗ[B] Derivation k (Localization.AtPrime p) (Localization.AtPrime p) where
  toFun := derivationLocalizationExtension p
  map_add' θ η := (derivationLocalizationExtension_eq_of_isExtensionOf p ((derivationLocalizationExtension_isExtensionOf p θ).add (derivationLocalizationExtension_isExtensionOf p η))).symm ▸ rfl
  map_smul' c θ := by
    rw [RingHom.id_apply, derivationLocalizationExtension_eq_of_isExtensionOf p ((derivationLocalizationExtension_isExtensionOf p θ).smul c)]
    ext a
    simp [Algebra.smul_def]

theorem derivationLocalizationExtensionLinear_apply (θ : Derivation k B B) : derivationLocalizationExtensionLinear p θ = derivationLocalizationExtension p θ := rfl

theorem exists_primeCompl_smul_isExtensionOf [Algebra.FiniteType k B] (δ : Derivation k (Localization.AtPrime p) (Localization.AtPrime p)) :
    ∃ s : p.primeCompl, ∃ θ : Derivation k B B, IsExtensionOf (algebraMap B (Localization.AtPrime p) s • δ) θ := by
  classical
  set L := Localization.AtPrime p
  have inj := localization_algebraMap_injective p
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k B).FG)
  choose z hz using fun x : B => IsLocalization.surj p.primeCompl (δ (algebraMap B L x))
  let s : B → p.primeCompl := fun x => (z x).2
  let s0 : p.primeCompl := ∏ x ∈ t, s x

  let S : Subalgebra k B :=
    { carrier := {b | ∃ c : B, algebraMap B L s0 * δ (algebraMap B L b) = algebraMap B L c}
      mul_mem' := by
        rintro b b' ⟨c, hc⟩ ⟨c', hc'⟩
        refine ⟨b * c' + b' * c, ?_⟩
        rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add, map_add, map_mul, map_mul,
          ← hc, ← hc']
        ring
      add_mem' := by
        rintro b b' ⟨c, hc⟩ ⟨c', hc'⟩
        refine ⟨c + c', ?_⟩
        rw [map_add, map_add, mul_add, hc, hc', map_add]
      algebraMap_mem' := by
        intro r
        refine ⟨0, ?_⟩
        rw [← IsScalarTower.algebraMap_apply, Derivation.map_algebraMap, mul_zero, map_zero] }
  have htS : (t : Set B) ⊆ S := by
    intro x hx
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem s hx
    refine ⟨(c : B) * (z x).1, ?_⟩
    have h0 : ((s0 : p.primeCompl) : B) = (s x : B) * (c : B) := by
      simp only [s0, hc, Submonoid.coe_mul]
    have hx' := hz x
    rw [h0, map_mul, map_mul, ← hx']
    simp only [s]
    ring
  have hall : ∀ b : B, ∃ c : B, algebraMap B L s0 * δ (algebraMap B L b) = algebraMap B L c := by
    intro b
    have : b ∈ Algebra.adjoin k (t : Set B) := by rw [ht]; trivial
    exact (Algebra.adjoin_le htS) this
  choose f hf using hall
  let θ : Derivation k B B :=
    { toFun := f
      map_add' := by
        intro b b'
        apply inj
        rw [← hf, map_add, map_add, mul_add, hf, hf, map_add]
      map_smul' := by
        intro r b
        apply inj
        rw [← hf, RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul (algebraMap B L),
          map_mul (algebraMap B L), Derivation.leibniz, ← IsScalarTower.algebraMap_apply, Derivation.map_algebraMap, smul_zero,
          add_zero, smul_eq_mul, ← hf]
        ring
      map_one_eq_zero' := by
        show f 1 = 0
        apply inj
        rw [← hf, map_one, Derivation.map_one_eq_zero, mul_zero, map_zero]
      leibniz' := by
        intro b b'
        show f (b * b') = b • f b' + b' • f b
        apply inj
        rw [← hf, map_add, smul_eq_mul, smul_eq_mul, map_mul (algebraMap B L) b b', Derivation.leibniz,
          smul_eq_mul, smul_eq_mul, map_mul (algebraMap B L), map_mul (algebraMap B L), ← hf, ← hf]
        ring }
  refine ⟨s0, θ, fun b => ?_⟩
  rw [Derivation.smul_apply, smul_eq_mul]
  exact hf b

end Ext

end Foliation.AllRanks.Global.Assembly
