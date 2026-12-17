import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.ChartSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Blowup

noncomputable section

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts

theorem mem_nonZeroDivisors_of_ringEquiv {A C : Type u} [CommRing A] [CommRing C] (e : A ≃+* C) {x : A}
    (h : e x ∈ nonZeroDivisors C) : x ∈ nonZeroDivisors A := by
  rw [mem_nonZeroDivisors_iff_right] at h ⊢
  intro y hy
  apply e.injective
  rw [map_zero]
  exact h (e y) (by rw [← map_mul, hy, map_zero])

theorem exists_mul_eq_of_ringEquiv_apply_eq_mul {Γ' H : Type u} [CommRing Γ'] [CommRing H] (e : Γ' ≃+* H) {x y : Γ'} {γ f : H}
    (hx : e x = γ) (hy : e y = f * γ) : ∃ t, x * t = y :=
  ⟨e.symm f, e.injective (by rw [map_mul, hx, e.apply_symm_apply, hy, mul_comm])⟩

theorem pow_mul_eq_of_ringEquiv_apply {Γ' H : Type u} [CommRing Γ'] [CommRing H] (e : Γ' ≃+* H) {xc y z : Γ'} {γ ρ w : H} {n : ℕ}
    (hx : e xc = γ) (hyw : e y = w) (hρ : w * γ ^ n = ρ) (hz : e z = ρ) : xc ^ n * y = z :=
  e.injective (by rw [map_mul, map_pow, hx, hz, hyw, ← hρ, mul_comm])

theorem ringEquiv_apply_eq_of_mul_eq {Γ' H : Type u} [CommRing Γ'] [CommRing H] (e : Γ' ≃+* H) {xc t ya : Γ'} {γ f : H}
    (hγ : γ ∈ nonZeroDivisors H) (hx : e xc = γ) (hy : e ya = f * γ) (ht : xc * t = ya) : e t = f := by
  have h1 : γ * e t = f * γ := by
    calc γ * e t = e xc * e t := by rw [hx]
      _ = e (xc * t) := (map_mul e xc t).symm
      _ = f * γ := by rw [ht, hy]
  have h2 : (e t - f) * γ = 0 := by rw [sub_mul, mul_comm (e t), h1, sub_self]
  exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff_right.mp hγ) _ h2)

variable {S B : Scheme.{u}} {b : B ⟶ S} {U : S.Opens} (hU : IsAffineOpen U) {I : Ideal Γ(S, U)}
  {ιY : Desingularization.Blowup.affineBlowup I ⟶ B} [IsOpenImmersion ιY]
  (hcomm : ιY ≫ b = Desingularization.Blowup.AffineBlowup.toSpec I ≫ hU.fromSpec)

include hcomm

theorem appLE_mem_nonZeroDivisors_chart (c : ↥I) (le : ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) ≤ b ⁻¹ᵁ U) :
    b.appLE U _ le (c : Γ(S, U)) ∈ nonZeroDivisors Γ(B, ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)) := by
  have h := chartSectionsEquiv_appLE hU hcomm c le (c : Γ(S, U))
  apply mem_nonZeroDivisors_of_ringEquiv (chartSectionsEquiv ιY c)
  rw [h]
  exact Desingularization.Blowup.chartRingHom_mem_nonZeroDivisors I c

theorem exists_mul_appLE_eq_appLE_of_mem (c : ↥I) (le : ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) ≤ b ⁻¹ᵁ U) (k : Γ(S, U))
    (hk : k ∈ I) : ∃ t, b.appLE U _ le (c : Γ(S, U)) * t = b.appLE U _ le k :=
  exists_mul_eq_of_ringEquiv_apply_eq_mul (chartSectionsEquiv ιY c) (chartSectionsEquiv_appLE hU hcomm c le (c : Γ(S, U)))
    ((chartSectionsEquiv_appLE hU hcomm c le k).trans (Desingularization.Blowup.chartRingHom_coe_eq_chartFraction_mul I c ⟨k, hk⟩))

theorem exists_pow_mul_eq_appLE_of_mem_pow (c : ↥I) (le : ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) ≤ b ⁻¹ᵁ U)
    (y : Γ(B, ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤))) :
    ∃ (n : ℕ) (r : Γ(S, U)), r ∈ I ^ n ∧ b.appLE U _ le (c : Γ(S, U)) ^ n * y = b.appLE U _ le r := by
  have hw := exists_mem_pow_mul_pow_eq_chartRingHom I c (chartSectionsEquiv ιY c y)
  refine ⟨hw.choose, hw.choose_spec.choose, hw.choose_spec.choose_spec.1, ?_⟩
  have h1 := chartSectionsEquiv_appLE hU hcomm c le (c : Γ(S, U))
  have h2 := chartSectionsEquiv_appLE hU hcomm c le hw.choose_spec.choose
  exact pow_mul_eq_of_ringEquiv_apply (chartSectionsEquiv ιY c) h1 rfl hw.choose_spec.choose_spec.2 h2

theorem basicOpen_le_image_chart_of_mul_eq (c : ↥I) (le : ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) ≤ b ⁻¹ᵁ U) (a : Γ(S, U))
    (ha : a ∈ I) (t : Γ(B, ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)))
    (ht : b.appLE U _ le (c : Γ(S, U)) * t = b.appLE U _ le a) :
    B.basicOpen t ≤ ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart I ⟨a, ha⟩ ''ᵁ ⊤) := by
  have hψ : chartSectionsEquiv ιY c t = Desingularization.Blowup.chartFraction I c ⟨a, ha⟩ :=
    ringEquiv_apply_eq_of_mul_eq (chartSectionsEquiv ιY c) (Desingularization.Blowup.chartRingHom_mem_nonZeroDivisors I c)
      (chartSectionsEquiv_appLE hU hcomm c le (c : Γ(S, U)))
      ((chartSectionsEquiv_appLE hU hcomm c le a).trans (Desingularization.Blowup.chartRingHom_coe_eq_chartFraction_mul I c ⟨a, ha⟩)) ht
  have k1 : (Desingularization.Blowup.affineBlowup I).basicOpen ((ιY.appIso (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)).hom t) =
      (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) ⊓ ιY ⁻¹ᵁ B.basicOpen t :=
    (congrArg (fun φ => (Desingularization.Blowup.affineBlowup I).basicOpen (φ.hom t))
      (Scheme.Hom.appIso_hom' ιY (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤))).trans
      (Scheme.basicOpen_appLE ιY _ _ _ t)
  have k2 : (ιY.appIso (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)).hom t =
      (Desingularization.Blowup.chartSectionsIso I c).hom (Desingularization.Blowup.chartFraction I c ⟨a, ha⟩) :=
    (chartSectionsIso_hom_chartSectionsEquiv ιY c t).symm.trans (congrArg (fun z => (Desingularization.Blowup.chartSectionsIso I c).hom z) hψ)
  intro x hx
  have hxV : x ∈ ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) := B.basicOpen_le t hx
  obtain ⟨y, hyV, rfl⟩ := hxV
  have hy : y ∈ (Desingularization.Blowup.affineBlowup I).basicOpen ((ιY.appIso (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)).hom t) := by
    rw [k1]; exact ⟨hyV, hx⟩
  rw [k2] at hy
  have hy2 := basicOpen_chartFraction_le_opensRange I c ⟨a, ha⟩ hy
  rw [← Scheme.Hom.image_top_eq_opensRange] at hy2
  exact ⟨y, hy2, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts
