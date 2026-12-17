import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.EquivariantVarietiesWithBoundary
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LocalizationAtPoint

open scoped NNReal

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.ToricMonomials

universe u

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {K : Type u} [Field K] [Algebra k K]
variable (A : Subalgebra vk.integer K) (p : Ideal A)

theorem le_localizationAt : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := fun _ hx => Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization.mem_localizationAt_of_mem p hx

noncomputable abbrev localizationAlgebra : Algebra A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) :=
  (Subalgebra.inclusion (le_localizationAt A p)).toRingHom.toAlgebra

theorem localizationAlgebra_apply (a : A) :
    ((@algebraMap A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) _ _ (localizationAlgebra A p) a : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) : K) = (a : K) := rfl

variable {A p}

theorem isLocalization_localizationAt (hp : p.IsPrime) :
    @IsLocalization A _ p.primeCompl (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) _ (localizationAlgebra A p) := by
  let _ := localizationAlgebra A p
  refine ⟨fun b => ?_, fun x => ?_, fun {a a'} h => ?_⟩
  · have hb : (b : A) ∉ p := b.2
    have hb0 : ((b : A) : K) ≠ 0 := fun h0 => hb (by rw [show (b : A) = 0 from Subtype.ext h0]; exact p.zero_mem)
    refine isUnit_iff_exists_inv.2 ⟨⟨((b : A) : K)⁻¹, Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization.inv_mem_localizationAt hb⟩, Subtype.ext ?_⟩
    change ((b : A) : K) * ((b : A) : K)⁻¹ = 1
    exact mul_inv_cancel₀ hb0
  · obtain ⟨a, b, hb, h⟩ := Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization.exists_mul_eq_of_mem_localizationAt hp x.2
    exact ⟨⟨a, ⟨b, hb⟩⟩, Subtype.ext h⟩
  · refine ⟨1, ?_⟩
    have h' := congrArg Subtype.val h
    change (a : K) = (a' : K) at h'
    have this := h'
    simp [Subtype.ext this]

end

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {K : Type u} [Field K] [Algebra k K]
variable {A : Subalgebra vk.integer K} {p : Ideal A} {T : Type u} [CommRing T]

theorem mem_idealSpan_of_mem_span {R : Subalgebra vk.integer K} {Y : Set R} {x : R} (hx : x ∈ Ideal.span Y) :
    (x : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Subtype.val '' Y) := by
  have := Submodule.mem_map_of_mem (f := Algebra.linearMap R K) hx
  rw [Submodule.map_span] at this
  exact this

theorem maximalIdeal_span_residueField_isAlgebraic_of_etale (hp : p.IsPrime) (φ : T →+* A) (het : φ.Etale) [IsLocalRing (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)] :
    (∀ x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p),
      x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) ((fun t => ((φ t : A) : K)) '' (p.comap φ))) ∧
    ∀ z : IsLocalRing.ResidueField (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p),
      IsAlgebraic (Subfield.closure (Set.range fun t : T =>
        IsLocalRing.residue (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) ⟨((φ t : A) : K), le_localizationAt A p (φ t).2⟩)) z := by
  classical
  set S := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p with hS
  letI : Algebra A S := localizationAlgebra A p
  haveI : IsLocalization p.primeCompl S := isLocalization_localizationAt hp
  letI : Algebra T A := φ.toAlgebra
  haveI : Algebra.Etale T A := het
  letI : Algebra T S := ((algebraMap A S).comp φ).toAlgebra
  haveI : IsScalarTower T A S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FormallyUnramified A S := .of_isLocalization p.primeCompl
  haveI : Algebra.FormallyUnramified T S := .comp T A S
  haveI : Algebra.EssFiniteType A S := .of_isLocalization S p.primeCompl
  haveI : Algebra.EssFiniteType T S := .comp T A S
  set P := p.comap φ with hP
  haveI : P.IsPrime := Ideal.comap_isPrime φ p
  have hTS : ∀ t, ((algebraMap T S t : S) : K) = ((φ t : A) : K) := fun _ => rfl
  have hmemmax : ∀ t ∈ P, algebraMap T S t ∈ IsLocalRing.maximalIdeal S := by
    intro t ht
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p S]
    exact Ideal.mem_map_of_mem (algebraMap A S) ht
  have hunit : ∀ y : P.primeCompl, IsUnit (algebraMap T S y) := by
    intro y
    change IsUnit (algebraMap A S (φ y))
    exact IsLocalization.map_units S (⟨φ y, y.2⟩ : p.primeCompl)
  set R₀ := Localization.AtPrime P
  letI : Algebra R₀ S := (IsLocalization.lift hunit).toAlgebra
  haveI : IsScalarTower T R₀ S := IsScalarTower.of_algebraMap_eq (fun t => (IsLocalization.lift_eq hunit t).symm)
  haveI : Algebra.FormallyUnramified R₀ S := .of_restrictScalars T R₀ S
  haveI : Algebra.EssFiniteType R₀ S := .of_comp T R₀ S
  have hmk : ∀ (t : T) (u : P.primeCompl),
      algebraMap R₀ S (IsLocalization.mk' R₀ t u) * algebraMap T S u = algebraMap T S t := by
    intro t u
    rw [IsScalarTower.algebraMap_apply T R₀ S u, ← map_mul, IsLocalization.mk'_spec,
      ← IsScalarTower.algebraMap_apply]
  haveI : IsLocalHom (algebraMap R₀ S) := by
    refine ⟨fun x hx => ?_⟩
    obtain ⟨⟨t, u⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl x
    have h1 : IsUnit (algebraMap T S t) := by rw [← hmk]; exact hx.mul (hunit u)
    rw [IsLocalization.AtPrime.isUnit_mk'_iff]
    exact fun htP => (IsLocalRing.mem_maximalIdeal _).1 (hmemmax t htP) h1
  have hmax := Algebra.FormallyUnramified.map_maximalIdeal (R := R₀) (S := S)
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq] at hmax
  refine ⟨fun x hx => ?_, fun z => ?_⟩
  · have hxS : (⟨x, hx.1⟩ : S) ∈ IsLocalRing.maximalIdeal S := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact hx.2 ((_root_.Desingularization.SemistableReduction.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem _ ⟨x, hx.1⟩).mp hu |>.elim fun h0 hi => ⟨hx.1, h0, hi⟩)
    rw [← hmax, Ideal.map] at hxS
    have := mem_idealSpan_of_mem_span hxS
    convert this using 2
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨algebraMap T S t, ⟨t, ht, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, rfl⟩
  · set F := Subfield.closure (Set.range fun t : T =>
      IsLocalRing.residue S ⟨((φ t : A) : K), le_localizationAt A p (φ t).2⟩) with hF
    have hgen : ∀ t : T, IsLocalRing.residue S (algebraMap T S t) ∈ F := fun t => Subfield.subset_closure ⟨t, rfl⟩
    have hrange : ∀ c : IsLocalRing.ResidueField R₀,
        algebraMap (IsLocalRing.ResidueField R₀) (IsLocalRing.ResidueField S) c ∈ F := by
      intro c
      obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
      obtain ⟨⟨t, u⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl r
      rw [IsLocalRing.ResidueField.algebraMap_residue]
      have hu : IsLocalRing.residue S (algebraMap T S u) ≠ 0 := by
        rw [ne_eq, IsLocalRing.residue_eq_zero_iff]
        exact fun h => (IsLocalRing.mem_maximalIdeal _).1 h (hunit u)
      have : IsLocalRing.residue S (algebraMap R₀ S (IsLocalization.mk' R₀ t u)) =
          IsLocalRing.residue S (algebraMap T S t) * (IsLocalRing.residue S (algebraMap T S u))⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ hu, ← map_mul, hmk]
      rw [this]
      exact F.mul_mem (hgen t) (F.inv_mem (hgen u))
    obtain ⟨P₀, hP₀, hz⟩ := (Algebra.IsAlgebraic.isAlgebraic z : IsAlgebraic (IsLocalRing.ResidueField R₀) z)
    let f : IsLocalRing.ResidueField R₀ →+* F :=
      (algebraMap (IsLocalRing.ResidueField R₀) (IsLocalRing.ResidueField S)).codRestrict F hrange
    refine ⟨P₀.map f, (Polynomial.map_ne_zero_iff f.injective).2 hP₀, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hz
end

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.ToricMonomials
