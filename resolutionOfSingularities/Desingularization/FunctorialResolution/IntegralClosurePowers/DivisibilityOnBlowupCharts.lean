import Desingularization.FunctorialResolution.IntegralClosurePowers.ChartSectionsEquivalence
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Blowup

noncomputable section

universe u

namespace Desingularization.FunctorialResolution.IntegralClosurePowers

theorem mem_nonZeroDivisors_of_ringEquiv {A C : Type u} [CommRing A] [CommRing C] (e : A ≃+* C) {x : A}
    (h : e x ∈ nonZeroDivisors C) : x ∈ nonZeroDivisors A := by
  have key : ∀ z : A, z * x = 0 → z = 0 := fun z hz => by
    apply e.injective
    rw [map_zero]
    exact (mem_nonZeroDivisors_iff.mp h).2 (e z) (by rw [← map_mul, hz, map_zero])
  exact mem_nonZeroDivisors_iff.mpr ⟨fun z hz => key z (by rw [mul_comm]; exact hz), key⟩

theorem dvd_of_ringEquiv {Γ' H : Type u} [CommRing Γ'] [CommRing H] (e : Γ' ≃+* H) {x y : Γ'} {γ f : H}
    (hx : e x = γ) (hy : e y = f * γ) : ∃ t, x * t = y := by
  refine ⟨e.symm f, e.injective ?_⟩
  rw [map_mul, e.apply_symm_apply, hx, hy, mul_comm]

theorem pow_mul_eq_of_ringEquiv {Γ' H : Type u} [CommRing Γ'] [CommRing H] (e : Γ' ≃+* H) {xc y z : Γ'} {γ ρ w : H} {n : ℕ}
    (hx : e xc = γ) (hyw : e y = w) (hρ : w * γ ^ n = ρ) (hz : e z = ρ) : xc ^ n * y = z := by
  apply e.injective
  rw [map_mul, map_pow, hx, hyw, hz, ← hρ, mul_comm]

private theorem basicOpen_chartSectionsIso_chartFraction_le {R : Type u} [CommRing R] (I : Ideal R)
    (c a : ↥I) :
    (Desingularization.Blowup.affineBlowup I).basicOpen
        ((Desingularization.Blowup.chartSectionsIso I c).hom (Desingularization.Blowup.chartFraction I c a)) ≤
      (Desingularization.Blowup.affineBlowupChart I a).opensRange := by
  have hloc : HomogeneousLocalization.Away.isLocalizationElem (reesGenerator_mem_reesGrading I c)
      (reesGenerator_mem_reesGrading I a) = chartFraction I c a := by
    apply HomogeneousLocalization.val_injective
    rw [chartFraction_eq_mk]
    simp only [HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk, pow_one]
  have hpre : affineBlowupChart I c ⁻¹ᵁ (affineBlowupChart I a).opensRange =
      PrimeSpectrum.basicOpen (chartFraction I c a) := by
    rw [opensRange_affineBlowupChart_eq_basicOpen, ← hloc]
    exact Proj.awayι_preimage_basicOpen (reesGrading I) (reesGenerator_mem_reesGrading I c) Nat.one_pos
      (reesGenerator_mem_reesGrading I a) Nat.one_pos
  have himg := Scheme.image_basicOpen (affineBlowupChart I c)
    ((Scheme.ΓSpecIso _).inv (chartFraction I c a))
  rw [basicOpen_eq_of_affine, ← chartSectionsIso_hom_apply] at himg
  rw [← himg, ← hpre, Scheme.Hom.image_preimage_eq_opensRange_inf]
  exact inf_le_right

theorem ringEquiv_cancel_of_mem_nonZeroDivisors {Γ' H : Type u} [CommRing Γ'] [CommRing H] (e : Γ' ≃+* H) {xc t ya : Γ'} {γ f : H}
    (hγ : γ ∈ nonZeroDivisors H) (hx : e xc = γ) (hy : e ya = f * γ) (ht : xc * t = ya) : e t = f := by
  have h1 : e xc * e t = e ya := by rw [← map_mul, ht]
  rw [hx, hy] at h1
  have h2 : (e t - f) * γ = 0 := by linear_combination h1
  exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hγ).2 _ h2)

variable {S B : Scheme.{u}} {b : B ⟶ S} {U : S.Opens} (hU : IsAffineOpen U) {I : Ideal Γ(S, U)}
  {ιY : Desingularization.Blowup.affineBlowup I ⟶ B} [IsOpenImmersion ιY]
  (hcomm : ιY ≫ b = Desingularization.Blowup.AffineBlowup.toSpec I ≫ hU.fromSpec)

include hcomm

theorem blowupChart_appLE_mem_nonZeroDivisors (c : ↥I) (le : ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) ≤ b ⁻¹ᵁ U) :
    b.appLE U _ le (c : Γ(S, U)) ∈ nonZeroDivisors Γ(B, ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)) := by
  refine mem_nonZeroDivisors_of_ringEquiv (chartSectionsEquiv ιY c) ?_
  rw [chartSectionsEquiv_appLE hU hcomm c le]
  exact Desingularization.Blowup.chartRingHom_mem_nonZeroDivisors I c

theorem blowupChart_appLE_dvd (c : ↥I) (le : ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) ≤ b ⁻¹ᵁ U) (k : Γ(S, U))
    (hk : k ∈ I) : ∃ t, b.appLE U _ le (c : Γ(S, U)) * t = b.appLE U _ le k := by
  refine dvd_of_ringEquiv (chartSectionsEquiv ιY c) (f := chartFraction I c ⟨k, hk⟩)
    (chartSectionsEquiv_appLE hU hcomm c le _) ?_
  rw [chartSectionsEquiv_appLE hU hcomm c le]
  exact chartRingHom_coe_eq_chartFraction_mul I c ⟨k, hk⟩

theorem blowupChart_exists_pow_mul_eq (c : ↥I) (le : ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) ≤ b ⁻¹ᵁ U)
    (y : Γ(B, ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤))) :
    ∃ (n : ℕ) (r : Γ(S, U)), r ∈ I ^ n ∧ b.appLE U _ le (c : Γ(S, U)) ^ n * y = b.appLE U _ le r := by
  have hex := exists_mul_pow_eq_chartRingHom (R := Γ(S, U)) I c (chartSectionsEquiv ιY c y)
  rcases hex with ⟨n, r, hr, hzr⟩
  refine ⟨n, r, hr, ?_⟩
  have hx := chartSectionsEquiv_appLE hU hcomm c le (c : Γ(S, U))
  have hz := chartSectionsEquiv_appLE hU hcomm c le r
  exact pow_mul_eq_of_ringEquiv (chartSectionsEquiv ιY c) hx rfl hzr hz

theorem blowupChart_basicOpen_le_of_mul_eq (c : ↥I) (le : ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) ≤ b ⁻¹ᵁ U) (a : Γ(S, U))
    (ha : a ∈ I) (t : Γ(B, ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)))
    (ht : b.appLE U _ le (c : Γ(S, U)) * t = b.appLE U _ le a) :
    B.basicOpen t ≤ ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart I ⟨a, ha⟩ ''ᵁ ⊤) := by
  have hte : chartSectionsEquiv ιY c t = chartFraction I c ⟨a, ha⟩ :=
    ringEquiv_cancel_of_mem_nonZeroDivisors (chartSectionsEquiv ιY c)
      (chartRingHom_mem_nonZeroDivisors I c) (chartSectionsEquiv_appLE hU hcomm c le _)
      (by rw [chartSectionsEquiv_appLE hU hcomm c le]
          exact chartRingHom_coe_eq_chartFraction_mul I c ⟨a, ha⟩) ht
  have hs : (ιY.appIso (affineBlowupChart I c ''ᵁ ⊤)).hom t =
      (chartSectionsIso I c).hom (chartFraction I c ⟨a, ha⟩) :=
    (chartSectionsEquiv_spec ιY c t).symm.trans
      (congrArg (fun z => (chartSectionsIso I c).hom z) hte)
  have hB : B.basicOpen t =
      ιY ''ᵁ (affineBlowup I).basicOpen ((ιY.appIso (affineBlowupChart I c ''ᵁ ⊤)).hom t) := by
    have h := Scheme.image_basicOpen ιY (U := affineBlowupChart I c ''ᵁ ⊤)
      ((ιY.appIso (affineBlowupChart I c ''ᵁ ⊤)).hom t)
    refine Eq.trans ?_ h.symm
    congr 1
    exact (Iso.hom_inv_id_apply (ιY.appIso (affineBlowupChart I c ''ᵁ ⊤)) t).symm
  have hle := basicOpen_chartSectionsIso_chartFraction_le I c ⟨a, ha⟩
  calc B.basicOpen t
      = ιY ''ᵁ (affineBlowup I).basicOpen ((ιY.appIso (affineBlowupChart I c ''ᵁ ⊤)).hom t) := hB
    _ = ιY ''ᵁ (affineBlowup I).basicOpen ((chartSectionsIso I c).hom (chartFraction I c ⟨a, ha⟩)) :=
        congrArg (fun z => ιY ''ᵁ (affineBlowup I).basicOpen z) hs
    _ ≤ ιY ''ᵁ (affineBlowupChart I ⟨a, ha⟩).opensRange := ιY.image_mono hle
    _ = ιY ''ᵁ (affineBlowupChart I ⟨a, ha⟩ ''ᵁ ⊤) := by rw [Scheme.Hom.image_top_eq_opensRange]

end Desingularization.FunctorialResolution.IntegralClosurePowers
