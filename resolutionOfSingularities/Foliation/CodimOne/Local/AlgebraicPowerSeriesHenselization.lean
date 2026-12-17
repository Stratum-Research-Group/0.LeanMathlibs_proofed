import Foliation.CodimOne.Local.HenselizationAtOriginExists
import Foliation.CodimOne.Local.HenselizationAtOriginRegular
import Foliation.CodimOne.ExternalFacts.CitedStatements
import Foliation.Curves.Local.Derivations.MvPowerSeriesHenselian

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

universe u

namespace Foliation.CodimOne.Local

open IsLocalRing

theorem henselianLocalRing_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] [HenselianLocalRing A] (e : A ≃+* B) :
    HenselianLocalRing B := by
  haveI : Nontrivial B := e.toEquiv.symm.nontrivial
  haveI hL : IsLocalRing B := IsLocalRing.of_surjective' (e : A →+* B) e.surjective
  refine { toIsLocalRing := hL, is_henselian := ?_ }
  intro f hf a₀ h₀ h₁
  have hloc : ∀ b : B, b ∈ maximalIdeal B ↔ e.symm b ∈ maximalIdeal A := by
    intro b
    simp only [mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro h hu; exact h (by simpa using hu.map (e : A →+* B))
    · intro h hu; exact h (hu.map (e.symm : B →+* A))
  have key : ∀ (g : Polynomial B) (b : B), (g.map (e.symm : B →+* A)).eval (e.symm b) = e.symm (g.eval b) := by
    intro g b
    rw [Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply (e.symm : B →+* A) b
  obtain ⟨a, ha, haa⟩ := HenselianLocalRing.is_henselian (f.map (e.symm : B →+* A)) (hf.map _) (e.symm a₀)
    (by rw [key]; exact (hloc _).1 h₀)
    (by rw [Polynomial.derivative_map, key]; exact h₁.map (e.symm : B →+* A))
  refine ⟨e a, ?_, ?_⟩
  · have h1 := ha.eq_zero
    have h2 := key f (e a)
    rw [RingEquiv.symm_apply_apply] at h2
    rw [h2] at h1
    show Polynomial.eval (e a) f = 0
    have := congrArg e h1
    simpa using this
  · rw [hloc, map_sub, RingEquiv.symm_apply_apply]; exact haa

theorem isHenselizationAtOrigin_of_algEquiv {κ R R₂ : Type u} [Field κ] [CommRing R] [CommRing R₂] [Algebra κ R]
    [Algebra κ R₂] {V : Type*} {y : V → R} (h : Statement.IsHenselizationAtOrigin κ R y) (e : R ≃ₐ[κ] R₂) :
    Statement.IsHenselizationAtOrigin κ R₂ (fun v => e (y v)) := by
  obtain ⟨hH, hy, hspan, hUP⟩ := h
  haveI := hH
  haveI hH2 : HenselianLocalRing R₂ := henselianLocalRing_of_ringEquiv e.toRingEquiv
  have hmax : ∀ r : R, r ∈ maximalIdeal R ↔ e r ∈ maximalIdeal R₂ := by
    intro r
    simp only [mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro h hu; exact h (by simpa using hu.map (e.symm : R₂ →+* R))
    · intro h hu; exact h (hu.map (e : R →+* R₂))
  refine ⟨hH2, fun v => (hmax _).1 (hy v), ?_, ?_⟩
  · apply le_antisymm
    · rw [Ideal.span_le]; rintro _ ⟨v, rfl⟩; exact (hmax _).1 (hy v)
    · intro b hb
      have : e.symm b ∈ maximalIdeal R := by rw [hmax]; simpa using hb
      rw [← hspan] at this
      have h2 := Ideal.mem_map_of_mem (e : R →+* R₂) this
      rw [Ideal.map_span] at h2
      have h3 : (e : R →+* R₂) '' Set.range y = Set.range (fun v => e (y v)) := by
        ext; simp
      rw [h3] at h2
      simpa using h2
  · intro B _ _ _ b hb
    obtain ⟨φ, hφ, huniq⟩ := hUP B b hb
    refine ⟨φ.comp e.symm.toAlgHom, fun v => by simp [hφ], fun ψ hψ => ?_⟩
    have := huniq (ψ.comp e.toAlgHom) (fun v => by simpa using hψ v)
    ext r
    have h2 := congrArg (fun χ : R →ₐ[κ] B => χ (e.symm r)) this
    simpa using h2

noncomputable def algebraicPowerSeriesSubalgebra (κ : Type u) [Field κ] (V : Type) [Fintype V] : Subalgebra κ (MvPowerSeries V κ) :=
  (Subalgebra.algebraicClosure (MvPolynomial V κ) (MvPowerSeries V κ)).restrictScalars κ

theorem mem_algebraicPowerSeriesSubalgebra {κ : Type u} [Field κ] {V : Type} [Fintype V] (g : MvPowerSeries V κ) :
    g ∈ algebraicPowerSeriesSubalgebra κ V ↔ IsAlgebraic (MvPolynomial V κ) g := Iff.rfl

theorem algebraicPowerSeriesSubalgebra_isHenselizationAtOrigin (hN : ExternalFacts.AlgebraicPowerSeriesIsHenselization.{u}) (κ : Type u) [Field κ] [CharZero κ]
    (V : Type) [Fintype V] :
    ∃ hX : ∀ v, (MvPowerSeries.X v : MvPowerSeries V κ) ∈ algebraicPowerSeriesSubalgebra κ V,
      Statement.IsHenselizationAtOrigin κ (algebraicPowerSeriesSubalgebra κ V) (fun v => ⟨MvPowerSeries.X v, hX v⟩) := by
  classical
  obtain ⟨H, iH, hdom, aH, y, hHens, -, halgH⟩ := exists_isHenselizationAtOrigin κ V
  haveI hPS : HenselianLocalRing (MvPowerSeries V κ) := Curves.Local.Derivations.mvPowerSeries_henselian V κ
  have hXm : ∀ v, (MvPowerSeries.X v : MvPowerSeries V κ) ∈ maximalIdeal (MvPowerSeries V κ) := by
    intro v
    rw [Curves.Local.Derivations.mvPowerSeries_maximalIdeal_eq_span_X]; exact Ideal.subset_span ⟨v, rfl⟩
  obtain ⟨hHH, hym, hspan, hUP⟩ := hHens
  haveI := hHH
  obtain ⟨α, hα, -⟩ := hUP (MvPowerSeries V κ) (fun v => MvPowerSeries.X v) hXm
  have hαinj : Function.Injective α :=
    completionMap_injective_of_isHenselizationAtOrigin y ⟨hHH, hym, hspan, hUP⟩ α hα
  have hαpoly : (α : H →+* MvPowerSeries V κ).comp (MvPolynomial.aeval y).toRingHom =
      algebraMap (MvPolynomial V κ) (MvPowerSeries V κ) := by
    have : α.comp (MvPolynomial.aeval y) = MvPolynomial.coeToMvPowerSeries.algHom κ := by
      apply MvPolynomial.algHom_ext; intro v; simp [hα]
    refine RingHom.ext (fun P => ?_)
    have := congrArg (fun φ : MvPolynomial V κ →ₐ[κ] MvPowerSeries V κ => φ P) this
    simp only [AlgHom.comp_apply, MvPolynomial.coeToMvPowerSeries.algHom_apply] at this
    exact this
  have hrange_le : ∀ h : H, α h ∈ algebraicPowerSeriesSubalgebra κ V := by
    intro h
    obtain ⟨Q, hQ0, hQ⟩ := halgH h
    refine ⟨Q, hQ0, ?_⟩
    rw [Polynomial.aeval_def, ← hαpoly]
    calc Polynomial.eval₂ ((α : H →+* MvPowerSeries V κ).comp (MvPolynomial.aeval y).toRingHom) (α h) Q
        = (α : H →+* MvPowerSeries V κ) (Polynomial.eval₂ (MvPolynomial.aeval y).toRingHom h Q) :=
          (Polynomial.hom_eval₂ Q _ _ h).symm
      _ = 0 := by rw [← Polynomial.eval_map, hQ, map_zero]

  set N := Fintype.card V
  let eqv : V ≃ Fin N := Fintype.equivFin V
  let ren : MvPowerSeries V κ ≃ₐ[κ] MvPowerSeries (Fin N) κ := MvPowerSeries.renameEquiv κ eqv
  have hren : ∀ g, ren g = MvPowerSeries.rename eqv g := fun g => rfl
  have hren_coe : ∀ p : MvPolynomial V κ, ren (p : MvPowerSeries V κ) =
      ((MvPolynomial.rename eqv p : MvPolynomial (Fin N) κ) : MvPowerSeries (Fin N) κ) := fun p => by
    rw [hren, MvPowerSeries.rename_coe]
  have hαq : ∀ q : MvPolynomial V κ, α (MvPolynomial.aeval y q) = (q : MvPowerSeries V κ) := fun q =>
    congrArg (fun φ : MvPolynomial V κ →+* MvPowerSeries V κ => φ q) hαpoly
  let H' : Subalgebra κ (MvPowerSeries (Fin N) κ) := α.range.map (ren : MvPowerSeries V κ →ₐ[κ] MvPowerSeries (Fin N) κ)
  have hpoly : Set.range (fun p : MvPolynomial (Fin N) κ => (p : MvPowerSeries (Fin N) κ)) ⊆ H' := by
    rintro _ ⟨p, rfl⟩
    refine Subalgebra.mem_map.2 ⟨α (MvPolynomial.aeval y (MvPolynomial.rename eqv.symm p)), ⟨_, rfl⟩, ?_⟩
    show ren (α (MvPolynomial.aeval y (MvPolynomial.rename eqv.symm p))) = _
    rw [hαq, hren_coe, MvPolynomial.rename_rename, Equiv.self_comp_symm, MvPolynomial.rename_id]
    rfl
  let eH : H ≃ₐ[κ] H' := (AlgEquiv.ofInjective α hαinj).trans
    (Subalgebra.equivMapOfInjective α.range (ren : MvPowerSeries V κ →ₐ[κ] MvPowerSeries (Fin N) κ) ren.injective)
  have heH : ∀ x, ((eH x : H') : MvPowerSeries (Fin N) κ) = ren (α x) := fun x => rfl
  have hmaxFin : maximalIdeal (MvPowerSeries (Fin N) κ) = Ideal.span (Set.range MvPowerSeries.X) :=
    Curves.Local.Derivations.mvPowerSeries_maximalIdeal_eq_span_X
  have hsub : ExternalFacts.IsHenselianLocalSubalgebra H' := by
    haveI hH' : HenselianLocalRing H' := henselianLocalRing_of_ringEquiv eH.toRingEquiv
    haveI hL' : IsLocalRing H' := hH'.toIsLocalRing
    refine ⟨hH', fun h' => ?_⟩
    obtain ⟨x, rfl⟩ := eH.surjective h'
    constructor
    · intro hm
      have hx : x ∈ maximalIdeal H := by
        rw [mem_maximalIdeal, mem_nonunits_iff]
        intro hu; exact (mem_maximalIdeal _).1 hm (hu.map eH)
      rw [← hspan] at hx
      have h1 := Ideal.mem_map_of_mem ((ren : MvPowerSeries V κ →+* MvPowerSeries (Fin N) κ).comp
        (α : H →+* MvPowerSeries V κ)) hx
      rw [Ideal.map_span] at h1
      rw [heH, hmaxFin]
      refine (Ideal.span_le.2 ?_) h1
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      show ren (α (y v)) ∈ _
      rw [hα, hren, MvPowerSeries.rename_X]
      exact Ideal.subset_span ⟨_, rfl⟩
    · intro hm
      rw [mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact (mem_maximalIdeal _).1 hm (hu.map (H'.val))
  have hmin := (hN κ N).2 H' hpoly hsub
  have hge : ∀ g ∈ algebraicPowerSeriesSubalgebra κ V, g ∈ α.range := by
    intro g hg
    have hcomm : (algebraMap (MvPolynomial (Fin N) κ) (MvPowerSeries (Fin N) κ)).comp
        (MvPolynomial.rename eqv : MvPolynomial V κ →ₐ[κ] MvPolynomial (Fin N) κ).toRingHom =
        (ren : MvPowerSeries V κ →+* MvPowerSeries (Fin N) κ).comp
          (algebraMap (MvPolynomial V κ) (MvPowerSeries V κ)) := by
      refine RingHom.ext (fun P => ?_)
      exact (hren_coe P).symm
    have hg' : ren g ∈ ExternalFacts.algebraicPowerSeriesSet κ N := by
      obtain ⟨Q, hQ0, hQ⟩ := hg
      refine ⟨Q.map (MvPolynomial.rename eqv : MvPolynomial V κ →ₐ[κ] MvPolynomial (Fin N) κ).toRingHom, ?_, ?_⟩
      · exact (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective _ eqv.injective)).2 hQ0
      · rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomm]
        calc Polynomial.eval₂ ((ren : MvPowerSeries V κ →+* MvPowerSeries (Fin N) κ).comp
              (algebraMap (MvPolynomial V κ) (MvPowerSeries V κ))) (ren g) Q
            = (ren : MvPowerSeries V κ →+* MvPowerSeries (Fin N) κ)
                (Polynomial.eval₂ (algebraMap (MvPolynomial V κ) (MvPowerSeries V κ)) g Q) :=
              (Polynomial.hom_eval₂ Q _ _ g).symm
          _ = 0 := by rw [← Polynomial.aeval_def, hQ, map_zero]
    obtain ⟨x, hx, hxeq⟩ := Subalgebra.mem_map.1 (hmin hg')
    have : x = g := ren.injective hxeq
    exact this ▸ hx
  have heq : α.range = algebraicPowerSeriesSubalgebra κ V :=
    le_antisymm (by rintro _ ⟨h, rfl⟩; exact hrange_le h) hge
  have hX : ∀ v, (MvPowerSeries.X v : MvPowerSeries V κ) ∈ algebraicPowerSeriesSubalgebra κ V := fun v => hα v ▸ hrange_le (y v)
  refine ⟨hX, ?_⟩
  have h1 := isHenselizationAtOrigin_of_algEquiv ⟨hHH, hym, hspan, hUP⟩
    ((AlgEquiv.ofInjective α hαinj).trans (Subalgebra.equivOfEq _ _ heq))
  have hfun : (fun v => ((AlgEquiv.ofInjective α hαinj).trans (Subalgebra.equivOfEq _ _ heq)) (y v)) =
      fun v => (⟨MvPowerSeries.X v, hX v⟩ : algebraicPowerSeriesSubalgebra κ V) := by
    funext v; apply Subtype.ext; simp [hα]
  rw [hfun] at h1
  exact h1

end Foliation.CodimOne.Local
