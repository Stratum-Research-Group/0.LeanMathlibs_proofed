import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.DegreeZeroFractions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.StalkMapRange
open AlgebraicGeometry CategoryTheory DirectSum

universe u

section

variable {Y Z : Scheme.{u}} (f : Y ⟶ Z) {V : Z.Opens} (hV : IsAffineOpen V) (hU : IsAffineOpen (f ⁻¹ᵁ V))
  (𝒜 : ℤ → AddSubgroup Γ(Y, f ⁻¹ᵁ V)) [GradedRing 𝒜]

include hV hU in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.range_stalkMap_eq_homogeneous_fractions {r0 : ℕ} (hr : 1 ≤ r0) {w : Γ(Y, f ⁻¹ᵁ V)} (hwd : w ∈ 𝒜 (-(r0 : ℤ))) (hwu : IsUnit w)
    (h0 : ∀ r, r ∈ 𝒜 0 ↔ ∃ t, f.app V t = r) (x : Y) (hx : x ∈ f ⁻¹ᵁ V) [IsDomain (Y.presheaf.stalk x)] :
    Set.range (f.stalkMap x) =
      {s | ∃ (l : ℤ) (a b : Γ(Y, f ⁻¹ᵁ V)), a ∈ 𝒜 l ∧ b ∈ 𝒜 l ∧ Y.presheaf.germ (f ⁻¹ᵁ V) x hx b ≠ 0 ∧
        s * Y.presheaf.germ (f ⁻¹ᵁ V) x hx b = Y.presheaf.germ (f ⁻¹ᵁ V) x hx a} := by
  have hgs : ∀ t, f.stalkMap x (Z.presheaf.germ V (f.base x) hx t) =
      Y.presheaf.germ (f ⁻¹ᵁ V) x hx (f.app V t) := fun t => Scheme.Hom.germ_stalkMap_apply f V x hx t
  ext s
  constructor
  · rintro ⟨σ', rfl⟩
    let := Z.presheaf.algebra_section_stalk ⟨f.base x, hx⟩
    have := hV.isLocalization_stalk ⟨f.base x, hx⟩
    obtain ⟨tt, rfl⟩ :=
      IsLocalization.mk'_surjective (hV.primeIdealOf ⟨f.base x, hx⟩).asIdeal.primeCompl σ'
    have hspec := IsLocalization.mk'_spec (Z.presheaf.stalk (f.base x)) tt.1 tt.2
    have hu : IsUnit (algebraMap Γ(Z, V) (Z.presheaf.stalk (f.base x)) (tt.2 : Γ(Z, V))) :=
      IsLocalization.map_units _ tt.2
    refine ⟨0, f.app V tt.1, f.app V tt.2, (h0 _).2 ⟨_, rfl⟩, (h0 _).2 ⟨_, rfl⟩, ?_, ?_⟩
    · rw [← hgs]
      exact (hu.map (f.stalkMap x).hom).ne_zero
    · rw [← hgs, ← hgs, ← map_mul]
      exact congrArg (f.stalkMap x).hom hspec
  · rintro ⟨l, a, b, ha, hb, hb0, hs⟩
    let := Y.presheaf.algebra_section_stalk ⟨x, hx⟩
    have := hU.isLocalization_stalk ⟨x, hx⟩
    set P := (hU.primeIdealOf ⟨x, hx⟩).asIdeal with hPdef
    obtain ⟨cd, hcd⟩ := IsLocalization.mk'_surjective P.primeCompl s
    obtain ⟨c, d⟩ := cd
    have hsd := IsLocalization.mk'_spec (Y.presheaf.stalk x) c d
    have hcd' : IsLocalization.mk' (Y.presheaf.stalk x) c d = s := hcd
    rw [hcd'] at hsd
    have hal : ∀ t : Γ(Y, f ⁻¹ᵁ V), algebraMap Γ(Y, f ⁻¹ᵁ V) (Y.presheaf.stalk x) t =
        Y.presheaf.germ (f ⁻¹ᵁ V) x hx t := fun _ => rfl
    have e : algebraMap Γ(Y, f ⁻¹ᵁ V) (Y.presheaf.stalk x) (c * b) =
        algebraMap Γ(Y, f ⁻¹ᵁ V) (Y.presheaf.stalk x) (a * (d : Γ(Y, f ⁻¹ᵁ V))) := by
      rw [map_mul, map_mul, ← hsd, hal b, hal a, ← hs]; ring
    obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists P.primeCompl (Y.presheaf.stalk x)).1 e
    have hud : (u : Γ(Y, f ⁻¹ᵁ V)) * d ∉ P := P.primeCompl.mul_mem u.2 d.2
    obtain ⟨N, D0, hN, hD, hDP, hDa⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.exists_degree_zero_fraction_of_mul_eq 𝒜 hr hwu hwd P ha hb hud
      (y := (u : Γ(Y, f ⁻¹ᵁ V)) * c) (by linear_combination (-1 : Γ(Y, f ⁻¹ᵁ V)) * hu)
    obtain ⟨t1, rfl⟩ := (h0 N).1 hN
    obtain ⟨t2, rfl⟩ := (h0 D0).1 hD
    have hsD : s * Y.presheaf.germ (f ⁻¹ᵁ V) x hx (f.app V t2) = Y.presheaf.germ (f ⁻¹ᵁ V) x hx (f.app V t1) := by
      apply mul_left_cancel₀ hb0
      have := congrArg (Y.presheaf.germ (f ⁻¹ᵁ V) x hx).hom hDa
      rw [map_mul, map_mul] at this
      rw [← mul_assoc, mul_comm _ s, hs, mul_comm, this]
    have hDu : IsUnit (Y.presheaf.germ (f ⁻¹ᵁ V) x hx (f.app V t2)) := by
      rw [← hal]; exact IsLocalization.map_units _ (⟨f.app V t2, hDP⟩ : P.primeCompl)
    have hzu : IsUnit (Z.presheaf.germ V (f.base x) hx t2) := by
      rw [← hgs] at hDu
      exact isUnit_of_map_unit (f.stalkMap x).hom _ hDu
    refine ⟨Z.presheaf.germ V (f.base x) hx t1 * ((hzu.unit⁻¹ : (Z.presheaf.stalk (f.base x))ˣ) : _), ?_⟩
    apply hDu.mul_left_injective
    simp only
    rw [hsD, ← hgs, ← hgs, ← map_mul, mul_assoc,
      IsUnit.val_inv_mul, mul_one]

include hV hU in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.exists_preimage_of_degree_zero_range (hinj : Function.Injective (f.app V)) (h0 : ∀ r, r ∈ 𝒜 0 ↔ ∃ t, f.app V t = r)
    (z : Z) (hz : z ∈ V) : ∃ y : Y, y ∈ f ⁻¹ᵁ V ∧ f.base y = z := by
  have hp := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.comap_map_eq_of_degree_zero_range 𝒜 (f.app V).hom hinj h0 (hV.primeIdealOf ⟨z, hz⟩).asIdeal
  obtain ⟨Q, hQ⟩ := (PrimeSpectrum.mem_range_comap_iff (f := (f.app V).hom)).2 hp
  have key := IsAffineOpen.SpecMap_appLE_fromSpec f hV hU le_rfl
  rw [Scheme.Hom.appLE_eq_app] at key
  let Q' : Spec Γ(Y, f ⁻¹ᵁ V) := Q
  have e : hV.fromSpec.base ((Spec.map (f.app V)).base Q') = f.base (hU.fromSpec.base Q') := by
    have := congrArg (fun h => h.base Q') key
    simpa only [Scheme.Hom.comp_base, TopCat.comp_app] using this
  refine ⟨hU.fromSpec.base Q', ?_, ?_⟩
  · have hm : hU.fromSpec.base Q' ∈ Set.range hU.fromSpec.base := ⟨Q', rfl⟩
    rw [hU.range_fromSpec] at hm
    exact hm
  · rw [← e]
    have e2 : (Spec.map (f.app V)).base Q' = hV.primeIdealOf ⟨z, hz⟩ := by
      rw [Spec.map_base]; exact hQ
    rw [e2]
    exact hV.fromSpec_primeIdealOf ⟨z, hz⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.StalkMapRange
