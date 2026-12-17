import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartFractionBasicOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartSectionsEquiv
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartCenterDivisibility
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.mem_nonZeroDivisors_of_ringEquiv {A C : Type u} [CommRing A] [CommRing C] (e : A ≃+* C) {x : A}
    (h : e x ∈ nonZeroDivisors C) : x ∈ nonZeroDivisors A := by
  rw [mem_nonZeroDivisors_iff_right] at h ⊢
  intro y hy
  apply e.injective
  rw [map_zero]
  exact h (e y) (by rw [← map_mul, hy, map_zero])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.dvd_of_ringEquiv_eq_mul {Γ' H : Type u} [CommRing Γ'] [CommRing H] (e : Γ' ≃+* H) {x y : Γ'} {γ f : H}
    (hx : e x = γ) (hy : e y = f * γ) : ∃ t, x * t = y := by
  refine ⟨e.symm f, e.injective ?_⟩
  rw [map_mul, hx, e.apply_symm_apply, hy, mul_comm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.pow_mul_eq_of_ringEquiv {Γ' H : Type u} [CommRing Γ'] [CommRing H] (e : Γ' ≃+* H) {xc y z : Γ'} {γ ρ w : H} {n : ℕ}
    (hx : e xc = γ) (hyw : e y = w) (hρ : w * γ ^ n = ρ) (hz : e z = ρ) : xc ^ n * y = z := by
  apply e.injective
  rw [map_mul, map_pow, hx, hz, hyw, ← hρ, mul_comm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ringEquiv_eq_of_mul_eq {Γ' H : Type u} [CommRing Γ'] [CommRing H] (e : Γ' ≃+* H) {xc t ya : Γ'} {γ f : H}
    (hγ : γ ∈ nonZeroDivisors H) (hx : e xc = γ) (hy : e ya = f * γ) (ht : xc * t = ya) : e t = f := by
  have h1 : γ * e t = f * γ := by
    rw [← hy, ← ht, map_mul, hx]
  have h2 : (e t - f) * γ = 0 := by rw [sub_mul, mul_comm (e t), h1, sub_self]
  exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff_right.mp hγ) _ h2)

variable {S B : Scheme.{u}} {b : B ⟶ S} {U : S.Opens} (hU : IsAffineOpen U) {I : Ideal Γ(S, U)}
  {ιY : _root_.Desingularization.Blowup.affineBlowup I ⟶ B} [IsOpenImmersion ιY]
  (hcomm : ιY ≫ b = _root_.Desingularization.Blowup.AffineBlowup.toSpec I ≫ hU.fromSpec)

include hcomm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.blowupChart_center_mem_nonZeroDivisors (c : ↥I) (le : ιY ''ᵁ (_root_.Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) ≤ b ⁻¹ᵁ U) :
    b.appLE U _ le (c : Γ(S, U)) ∈ nonZeroDivisors Γ(B, ιY ''ᵁ (_root_.Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)) := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.mem_nonZeroDivisors_of_ringEquiv (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSectionsEquiv ιY c)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSectionsEquiv_appLE hU hcomm c le (c : Γ(S, U))]
  exact _root_.Desingularization.Blowup.chartRingHom_mem_nonZeroDivisors I c

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.blowupChart_center_dvd (c : ↥I) (le : ιY ''ᵁ (_root_.Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) ≤ b ⁻¹ᵁ U) (k : Γ(S, U))
    (hk : k ∈ I) : ∃ t, b.appLE U _ le (c : Γ(S, U)) * t = b.appLE U _ le k :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.dvd_of_ringEquiv_eq_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSectionsEquiv ιY c) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSectionsEquiv_appLE hU hcomm c le (c : Γ(S, U)))
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSectionsEquiv_appLE hU hcomm c le k).trans (_root_.Desingularization.Blowup.chartRingHom_coe_eq_chartFraction_mul I c ⟨k, hk⟩))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.blowupChart_exists_pow_mul_eq (c : ↥I) (le : ιY ''ᵁ (_root_.Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) ≤ b ⁻¹ᵁ U)
    (y : Γ(B, ιY ''ᵁ (_root_.Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤))) :
    ∃ (n : ℕ) (r : Γ(S, U)), r ∈ I ^ n ∧ b.appLE U _ le (c : Γ(S, U)) ^ n * y = b.appLE U _ le r := by
  have hw := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.exists_mul_pow_eq_chartRingHom I c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSectionsEquiv ιY c y)
  obtain ⟨n, r, hr, hρ⟩ := hw
  exact ⟨n, r, hr, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.pow_mul_eq_of_ringEquiv (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSectionsEquiv ιY c) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSectionsEquiv_appLE hU hcomm c le (c : Γ(S, U))) rfl hρ
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSectionsEquiv_appLE hU hcomm c le r)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.blowupChart_basicOpen_le_chart (c : ↥I) (le : ιY ''ᵁ (_root_.Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) ≤ b ⁻¹ᵁ U) (a : Γ(S, U))
    (ha : a ∈ I) (t : Γ(B, ιY ''ᵁ (_root_.Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)))
    (ht : b.appLE U _ le (c : Γ(S, U)) * t = b.appLE U _ le a) :
    B.basicOpen t ≤ ιY ''ᵁ (_root_.Desingularization.Blowup.affineBlowupChart I ⟨a, ha⟩ ''ᵁ ⊤) := by
  have hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSectionsEquiv ιY c t = _root_.Desingularization.Blowup.chartFraction I c ⟨a, ha⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ringEquiv_eq_of_mul_eq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSectionsEquiv ιY c) (_root_.Desingularization.Blowup.chartRingHom_mem_nonZeroDivisors I c)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSectionsEquiv_appLE hU hcomm c le (c : Γ(S, U)))
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSectionsEquiv_appLE hU hcomm c le a).trans (_root_.Desingularization.Blowup.chartRingHom_coe_eq_chartFraction_mul I c ⟨a, ha⟩)) ht
  have k1 : (_root_.Desingularization.Blowup.affineBlowup I).basicOpen ((ιY.appIso (_root_.Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)).hom t) =
      (_root_.Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) ⊓ ιY ⁻¹ᵁ B.basicOpen t :=
    (congrArg (fun φ => (_root_.Desingularization.Blowup.affineBlowup I).basicOpen (φ.hom t))
      (Scheme.Hom.appIso_hom' ιY (_root_.Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤))).trans
      (Scheme.basicOpen_appLE ιY _ _ _ t)
  have k2 : (ιY.appIso (_root_.Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)).hom t =
      (_root_.Desingularization.Blowup.chartSectionsIso I c).hom (_root_.Desingularization.Blowup.chartFraction I c ⟨a, ha⟩) :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSectionsIso_chartSectionsEquiv ιY c t).symm.trans (congrArg (fun z => (_root_.Desingularization.Blowup.chartSectionsIso I c).hom z) hψ)
  intro x hx
  obtain ⟨y, hyV, rfl⟩ := B.basicOpen_le t hx
  have hy : y ∈ (_root_.Desingularization.Blowup.affineBlowup I).basicOpen ((ιY.appIso (_root_.Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)).hom t) := by
    rw [k1]
    exact ⟨hyV, hx⟩
  rw [k2] at hy
  have hy2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.basicOpen_chartFraction_le I c ⟨a, ha⟩ hy
  rw [← Scheme.Hom.image_top_eq_opensRange] at hy2
  exact ⟨y, hy2, rfl⟩

end

end
end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartCenterDivisibility
