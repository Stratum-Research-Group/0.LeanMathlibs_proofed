import Foliation.Curves.GaloisCharts.SeparatedSameChart

open Foliation.Statement CompleteModels

universe u

set_option linter.style.haveILetI false

namespace Foliation.Curves.GaloisCharts

theorem isUnit_iff_ne_zero_and_inv_mem_subalgebra {k L : Type u} [Field k] [Field L] [Algebra k L] (S : Subalgebra k L) (x : S) :
    IsUnit x ↔ (x : L) ≠ 0 ∧ (x : L)⁻¹ ∈ S := by
  constructor
  · intro hu
    obtain ⟨v, hxv⟩ := isUnit_iff_exists_inv.1 hu
    have h1 : (x : L) * (v : L) = 1 := congrArg Subtype.val hxv
    have hx0 : (x : L) ≠ 0 := left_ne_zero_of_mul_eq_one h1
    refine ⟨hx0, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]; exact v.2
  · rintro ⟨hx0, hxi⟩
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hxi⟩, Subtype.ext ?_⟩
    show (x : L) * (x : L)⁻¹ = 1
    exact mul_inv_cancel₀ hx0

theorem exists_centre_prime_of_le_localRing {k L : Type u} [Field k] [Field L] [Algebra k L] (O D : Subalgebra k L) [IsLocalRing O]
    (hDO : D ≤ O) : ∃ Q : Ideal D, Q.IsPrime ∧ ∀ a : D, a ∈ Q ↔ IsNonunitIn (O : Set L) (a : L) := by
  refine ⟨(IsLocalRing.maximalIdeal O).comap (Subalgebra.inclusion hDO), Ideal.comap_isPrime _ _, fun a => ?_⟩
  show Subalgebra.inclusion hDO a ∈ IsLocalRing.maximalIdeal O ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero_and_inv_mem_subalgebra]
  simp only [Subalgebra.coe_inclusion, IsNonunitIn, SetLike.mem_coe, ne_eq, not_and]
  tauto

theorem exists_resolutionLocalRings_lift_of_etale (hS3b : ResolutionLocalRingsEtaleCompatible.{u}) (hAw : LocalizationAwayIsEtale.{u})
    (R : Hironaka.ResolutionRule.{u}) (hR : IsFunctorialEquivariantResolutionRule R)
    {k K L L'' : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [FiniteDimensional K L] [IsGalois K L]
    [Field L''] [Algebra K L''] [Algebra k L''] [IsScalarTower k K L''] [Algebra L L''] [IsScalarTower k L L'']
    [IsScalarTower K L L'']
    (A : Subalgebra k K) (hAfg : A.FG) (hAfr : HasFractionField k A) (hAic : IsIntegrallyClosed A)
    (hDt : (integralClosureIn k A L).FG) (A₀ : Subalgebra k K) (hD'' : (integralClosureIn k A₀ L'').FG)
    (hD''fr : HasFractionField k (integralClosureIn k A₀ L'')) (f : K) (hf : f ∈ A) (hf0 : f ≠ 0)
    (φ : awaySubalgebra k (integralClosureIn k A L) (algebraMap K L f) →ₐ[k] integralClosureIn k A₀ L'')
    (hφ : ∀ a, (φ a : L'') = algebraMap L L'' a) (hφet : φ.toRingHom.Etale)
    (hφs : ∀ Q : Ideal (awaySubalgebra k (integralClosureIn k A L) (algebraMap K L f)), Q.IsPrime →
        ∃ Q'' : Ideal (integralClosureIn k A₀ L''), Q''.IsPrime ∧ Q''.comap φ.toRingHom = Q)
    (O : Subalgebra k L) (hO : O ∈ resolutionLocalRings R k (integralClosureIn k A L) hDt) (hfu : (algebraMap K L f)⁻¹ ∈ O) :
    ∃ O'' ∈ resolutionLocalRings R k (integralClosureIn k A₀ L'') hD'', comapBaseField k K O'' = comapBaseField k K O := by
  classical
  obtain ⟨-, hDfr, hDic, -, hres⟩ := integralClosureGaloisProperties k K L A hAfg hAfr hAic
  have hhD : algebraMap K L f ∈ (integralClosureIn k A L) := by
    have : f ∈ comapBaseField k K (integralClosureIn k A L) := by rw [hres]; exact hf
    simpa [comapBaseField, IsScalarTower.coe_toAlgHom'] using this
  have hh0 : algebraMap K L f ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).2 hf0
  obtain ⟨hAwfg, hAwfr, ψ, hψ, hψet⟩ := hAw k L (integralClosureIn k A L) hDt hDfr _ hhD hh0

  haveI : IsLocalRing O := by
    have := (resolutionLocalRingsRegular R hR k L (integralClosureIn k A L) hDt hDfr hDic) O hO
    infer_instance
  have hDtO : integralClosureIn k A L ≤ O := resolutionLocalRingsContainBase R hR k L (integralClosureIn k A L) hDt hDfr hDic O hO
  have hDwO : (awaySubalgebra k (integralClosureIn k A L) (algebraMap K L f)) ≤ O := by
    apply Algebra.adjoin_le
    intro x hx
    rcases hx with rfl | hx
    · exact hfu
    · exact hDtO hx
  obtain ⟨Q, hQ, hQc⟩ := exists_centre_prime_of_le_localRing O (awaySubalgebra k (integralClosureIn k A L) (algebraMap K L f)) hDwO

  have h1 := (hS3b R hR k L L (integralClosureIn k A L) hDt (awaySubalgebra k (integralClosureIn k A L) (algebraMap K L f)) hAwfg hDfr hAwfr ψ (fun a => by rw [hψ]; rfl) hψet).2 O hO Q hQ
    (fun a => by rw [hQc, hψ])
  obtain ⟨O', hO', hO'eq⟩ := h1
  have hO'O : O' = O := by
    rw [← hO'eq]; ext x
    show x ∈ O' ↔ IsScalarTower.toAlgHom k L L x ∈ O'
    rw [IsScalarTower.coe_toAlgHom', Algebra.algebraMap_self, RingHom.id_apply]
  rw [hO'O] at hO'

  obtain ⟨Q'', hQ'', hQ''c⟩ := hφs Q hQ
  have h2 := (hS3b R hR k L L'' (awaySubalgebra k (integralClosureIn k A L) (algebraMap K L f)) hAwfg (integralClosureIn k A₀ L'') hD'' hAwfr hD''fr φ hφ hφet).2 O hO' Q'' hQ''
    (fun a => by
      rw [← hQc a]
      show φ a ∈ Q'' ↔ a ∈ Q
      rw [← hQ''c]; rfl)
  obtain ⟨O'', hO'', hO''eq⟩ := h2
  refine ⟨O'', hO'', ?_⟩
  ext a
  show IsScalarTower.toAlgHom k K L'' a ∈ O'' ↔ IsScalarTower.toAlgHom k K L a ∈ O
  rw [← hO''eq]
  show _ ↔ IsScalarTower.toAlgHom k L L'' (IsScalarTower.toAlgHom k K L a) ∈ O''
  rw [IsScalarTower.coe_toAlgHom', IsScalarTower.coe_toAlgHom', IsScalarTower.coe_toAlgHom',
    ← IsScalarTower.algebraMap_apply]

end Foliation.Curves.GaloisCharts

namespace Foliation.Curves.GaloisCharts

open GaloisCharts

theorem descendedResolutionSeparatedAcrossCharts_of (hS3b : ResolutionLocalRingsEtaleCompatible.{u}) (hSame : DescendedResolutionSeparatedSameChart.{u}) (hC : ExistsCommonCentreOnPieces.{u})
    (hU : LocalEquationRatioIsUnit.{u}) (hCO : ExistsCommonBasicOpen.{u}) (hAw : LocalizationAwayIsEtale.{u}) (hCE : ExistsCommonEtaleChart.{u}) :
    DescendedResolutionSeparatedAcrossCharts.{u} := by
  intro R hR k K L₁ L₂ _ _ _ _ _ _ _ _ _ _ _ _ D hD0 sX AX sW AW m hW A₁ G₁ l₁ hA₁ g₁ ζ₁ hc₁ h₁
    A₂ G₂ l₂ hA₂ g₂ ζ₂ hc₂ h₂ O₁ hO₁ O₂ hO₂ V hVk hd₁ hd₂
  classical
  haveI : FiniteDimensional K L₁ := hc₁.1
  haveI : IsGalois K L₁ := hc₁.2.1
  haveI : FiniteDimensional K L₂ := hc₂.1
  haveI : IsGalois K L₂ := hc₂.2.1

  obtain ⟨-, hD₁fr, hD₁ic, -, hres₁⟩ := integralClosureGaloisProperties k K L₁ A₁ hA₁.1 hA₁.2.1 hA₁.2.2.1
  obtain ⟨-, hD₂fr, hD₂ic, -, hres₂⟩ := integralClosureGaloisProperties k K L₂ A₂ hA₂.1 hA₂.2.1 hA₂.2.2.1
  have hD₁O := resolutionLocalRingsContainBase R hR k L₁ (integralClosureIn k A₁ L₁) h₁ hD₁fr hD₁ic O₁ hO₁
  have hD₂O := resolutionLocalRingsContainBase R hR k L₂ (integralClosureIn k A₂ L₂) h₂ hD₂fr hD₂ic O₂ hO₂
  have hA₁O : ∀ a ∈ A₁, a ∈ comapBaseField k K O₁ := fun a ha => by
    have : a ∈ comapBaseField k K (integralClosureIn k A₁ L₁) := by rw [hres₁]; exact ha
    exact hD₁O this
  have hA₂O : ∀ a ∈ A₂, a ∈ comapBaseField k K O₂ := fun a ha => by
    have : a ∈ comapBaseField k K (integralClosureIn k A₂ L₂) := by rw [hres₂]; exact ha
    exact hD₂O this
  have hA₁V : (A₁ : Set K) ⊆ V := fun a ha => hd₁.1 (hA₁O a ha)
  have hA₂V : (A₂ : Set K) ⊆ V := fun a ha => hd₂.1 (hA₂O a ha)

  obtain ⟨R₀, hR₁, hR₂, hR₀V⟩ := hC k K D hD0 sX AX sW AW m hW A₁ G₁ l₁ hA₁ A₂ G₂ l₂ hA₂ V hVk hA₁V hA₂V
  obtain ⟨hu, hui⟩ := hU k K D hD0 sX AX sW AW m hW A₁ G₁ l₁ hA₁ A₂ G₂ l₂ hA₂ R₀ hR₁ hR₂
  have hG₁ : G₁ ≠ 0 := (hA₁.2.2.2.2.1 R₀ hR₁).1
  have hG₂ : G₂ ≠ 0 := (hA₂.2.2.2.2.1 R₀ hR₂).1
  have hui' : (G₂ / G₁)⁻¹ ∈ R₀ := by rw [inv_div]; exact hui
  obtain ⟨f₁, f₂, A₀, hf₁, hf₂, hf₁0, hf₂0, hf₁i, hf₂i, hA₀₁, hA₀₂, huA, huiA, hA₀fg, hA₀fr, hA₀ic⟩ :=
    hCO k K A₁ A₂ R₀ hA₁.1 hA₁.2.1 hA₁.2.2.1 hA₂.1 hA₂.2.1 hA₂.2.2.1 hR₁ hR₂ (G₂ / G₁) hu
      (div_ne_zero hG₂ hG₁) hui'
  have huiA' : G₁ / G₂ ∈ A₀ := by rw [← inv_div]; exact huiA

  obtain ⟨L'', _, _, _, _, _, _, _, _, _, _, hfd, hgal, ⟨φ₁, hφ₁, hφ₁et, hφ₁s⟩, ⟨φ₂, hφ₂, hφ₂et, hφ₂s⟩⟩ :=
    hCE k K L₁ L₂ m A₁ A₂ A₀ G₁ G₂ f₁ f₂ hA₁.1 hA₁.2.1 hA₁.2.2.1 hA₂.1 hA₂.2.1 hA₂.2.2.1 hf₁ hf₁0 hf₂ hf₂0
      hA₀₁ hA₀₂ hG₁ hG₂ huA huiA' g₁ ζ₁ hc₁ g₂ ζ₂ hc₂
  haveI := hfd
  haveI := hgal
  obtain ⟨hD''fg, hD''fr, -, -, -⟩ := integralClosureGaloisProperties k K L'' A₀ hA₀fg hA₀fr hA₀ic

  have hunit : ∀ (O : Set K) (f : K), RingDominates O (V : Set K) → f ∈ O → f ≠ 0 → f⁻¹ ∈ R₀ → f⁻¹ ∈ O := by
    intro O f hdO hfO hf0 hfi
    have hfV : f⁻¹ ∈ V := hR₀V.1 hfi
    have hnn : ¬ IsNonunitIn (V : Set K) f := by
      simp only [IsNonunitIn, not_or, not_not]; exact ⟨hf0, hfV⟩
    have h2 : ¬ IsNonunitIn O f := fun h => hnn ((hdO.2 f hfO).1 h)
    simp only [IsNonunitIn, not_or, not_not] at h2
    exact h2.2
  have hf₁u : (algebraMap K L₁ f₁)⁻¹ ∈ O₁ := by
    have h4 : IsScalarTower.toAlgHom k K L₁ f₁⁻¹ ∈ O₁ := hunit _ f₁ hd₁ (hA₁O f₁ hf₁) hf₁0 hf₁i
    rw [IsScalarTower.coe_toAlgHom', map_inv₀] at h4; exact h4
  have hf₂u : (algebraMap K L₂ f₂)⁻¹ ∈ O₂ := by
    have h4 : IsScalarTower.toAlgHom k K L₂ f₂⁻¹ ∈ O₂ := hunit _ f₂ hd₂ (hA₂O f₂ hf₂) hf₂0 hf₂i
    rw [IsScalarTower.coe_toAlgHom', map_inv₀] at h4; exact h4

  obtain ⟨O₁'', hO₁'', hr₁⟩ := exists_resolutionLocalRings_lift_of_etale hS3b hAw R hR A₁ hA₁.1 hA₁.2.1 hA₁.2.2.1 h₁ A₀ hD''fg hD''fr f₁ hf₁
    hf₁0 φ₁ hφ₁ hφ₁et hφ₁s O₁ hO₁ hf₁u
  obtain ⟨O₂'', hO₂'', hr₂⟩ := exists_resolutionLocalRings_lift_of_etale hS3b hAw R hR A₂ hA₂.1 hA₂.2.1 hA₂.2.2.1 h₂ A₀ hD''fg hD''fr f₂ hf₂
    hf₂0 φ₂ hφ₂ hφ₂et hφ₂s O₂ hO₂ hf₂u
  have := hSame R hR k K L'' A₀ hA₀fg hA₀fr hA₀ic hD''fg O₁'' hO₁'' O₂'' hO₂'' V hVk (hr₁ ▸ hd₁) (hr₂ ▸ hd₂)
  rw [← hr₁, ← hr₂]; exact this

theorem descendedResolutionSeparatedAcrossCharts_of' (hS3b : ResolutionLocalRingsEtaleCompatible.{u}) (h6 : ResolutionLocalRingsAutStable.{u}) (h7 : ResolutionEquivariantSmoothAffineCover.{u}) (hC : ExistsCommonCentreOnPieces.{u})
    (hU : LocalEquationRatioIsUnit.{u}) (hCO : ExistsCommonBasicOpen.{u}) (hAw : LocalizationAwayIsEtale.{u}) (hCE : ExistsCommonEtaleChart.{u}) :
    DescendedResolutionSeparatedAcrossCharts.{u} :=
  descendedResolutionSeparatedAcrossCharts_of hS3b (descendedResolutionSeparatedSameChart_of h6 h7) hC hU hCO hAw hCE

end Foliation.Curves.GaloisCharts
