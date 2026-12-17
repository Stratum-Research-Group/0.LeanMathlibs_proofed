import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictResidue
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LiftsSncCoordinatesFromClosure
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {R ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

theorem isLocalSubalgebra_of_isEssentiallyFiniteType (hR : IsEssentiallyFiniteType R) : IsLocalSubalgebra R := by
  obtain ⟨A, _, _, hA⟩ := hR; exact (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hA).1

theorem mul_mem_nonUnitsIn {S : Subalgebra k K} (hS : IsLocalSubalgebra S) {a f : K} (ha : a ∈ S) (hf : f ∈ nonUnitsIn S) : a * f ∈ nonUnitsIn S := by
  rw [← Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.spanIn_nonUnitsIn_eq_self hS]
  have := Submodule.smul_mem (Submodule.span S (nonUnitsIn S)) (⟨a, ha⟩ : S) (Submodule.subset_span hf)
  rwa [Subalgebra.smul_def] at this

theorem add_mem_nonUnitsIn {S : Subalgebra k K} (hS : IsLocalSubalgebra S) {f g : K} (hf : f ∈ nonUnitsIn S) (hg : g ∈ nonUnitsIn S) :
    f + g ∈ nonUnitsIn S := by
  rw [← Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.spanIn_nonUnitsIn_eq_self hS]
  exact Submodule.add_mem _ (Submodule.subset_span hf) (Submodule.subset_span hg)

theorem spanIn_subset_nonUnitsIn {S : Subalgebra k K} (hS : IsLocalSubalgebra S) {T : Set K} (hT : T ⊆ nonUnitsIn S) : spanIn S T ⊆ nonUnitsIn S := by
  rw [← Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.spanIn_nonUnitsIn_eq_self hS]; exact Submodule.span_mono hT

theorem isLocalSubalgebra_residueImage (hR : IsLocalSubalgebra R) (hρ : IsResidueMap ξ ρ) (h : R ≤ ξ) : IsLocalSubalgebra (residueImage ρ R) := by
  intro x hx
  obtain ⟨b, rfl⟩ := (mem_residueImage_iff h).1 hx
  rcases hR _ b.2 with hb | hb
  · exact Or.inl (isUnitIn_restrictResidue hρ h b hb)
  · right
    have := isUnitIn_restrictResidue hρ h (1 - b) (by simpa using hb)
    simpa using this

theorem residueImage_eq_map {A : Subalgebra k K} (h : A ≤ ξ) : residueImage ρ A = (⊤ : Subalgebra k A).map (restrictResidue ρ h) := by
  ext z; rw [mem_residueImage_iff h, Subalgebra.mem_map]
  constructor
  · rintro ⟨b, rfl⟩; exact ⟨b, trivial, rfl⟩
  · rintro ⟨b, _, rfl⟩; exact ⟨b, rfl⟩

theorem map_ne_zero_of_isUnitIn (hρ : IsResidueMap ξ ρ) (f : ξ) (hf : IsUnitIn ξ (f : K)) : ρ f ≠ 0 := fun h0 => (hρ.2 f).1 h0 hf

theorem map_div_of_isUnitIn (hρ : IsResidueMap ξ ρ) (f a b : ξ) (hb : IsUnitIn ξ (b : K)) (hf : (f : K) = a / b) :
    ρ f = ρ a / ρ b := by
  have hb0 := map_ne_zero_of_isUnitIn hρ b hb
  rw [eq_div_iff hb0, ← map_mul]; congr 1; apply Subtype.ext
  show (f : K) * b = a
  rw [hf, div_mul_cancel₀ _ hb.2.1]

theorem isEssentiallyFiniteType_residueImage (hR : IsEssentiallyFiniteType R) (hξ : ξ ∈ spec R) (hρ : IsResidueMap ξ ρ) : IsEssentiallyFiniteType (residueImage ρ R) := by
  obtain ⟨A, hfg, hfr, hA⟩ := hR
  have hAR : A ≤ R := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hA
  have hRξ : R ≤ ξ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hξ
  have hAξ : A ≤ ξ := hAR.trans hRξ
  have hξA : ξ ∈ spec A := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_trans hA hξ
  have hRloc := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hA
  refine ⟨residueImage ρ A, ?_, ?_, ?_⟩
  · rw [residueImage_eq_map hAξ]
    exact Subalgebra.FG.map _ (Subalgebra.fg_top A |>.2 hfg)
  · intro x
    obtain ⟨f, rfl⟩ := hρ.1 x
    obtain ⟨a, ha, b, hb, hbu, hf⟩ := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hξA).2.2 f f.2
    refine ⟨restrictResidue ρ hAξ ⟨a, ha⟩, restrictResidue_mem_residueImage hAξ _, restrictResidue ρ hAξ ⟨b, hb⟩, restrictResidue_mem_residueImage hAξ _, map_ne_zero_of_isUnitIn hρ _ hbu, ?_⟩
    exact map_div_of_isUnitIn hρ f _ _ hbu hf
  · refine Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.2 ⟨isLocalSubalgebra_residueImage hRloc.1 hρ hRξ, ?_, ?_⟩
    · intro z hz
      obtain ⟨a, rfl⟩ := (mem_residueImage_iff hAξ).1 hz
      exact (mem_residueImage_iff hRξ).2 ⟨⟨a, hAR a.2⟩, rfl⟩
    · intro z hz
      obtain ⟨f, rfl⟩ := (mem_residueImage_iff hRξ).1 hz
      obtain ⟨a, ha, b, hb, hbu, hf⟩ := hRloc.2.2 f f.2
      refine ⟨restrictResidue ρ hAξ ⟨a, ha⟩, restrictResidue_mem_residueImage hAξ _, restrictResidue ρ hAξ ⟨b, hb⟩, restrictResidue_mem_residueImage hAξ _, ?_, ?_⟩
      · exact isUnitIn_restrictResidue hρ hRξ ⟨b, hAR hb⟩ hbu
      · exact map_div_of_isUnitIn hρ _ _ _ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mono hRξ hbu) hf

theorem le_of_closureIdeal_subset {ξ' : Subalgebra k K} (hξ : ξ ∈ spec R) (hξ' : ξ' ∈ spec R) (hcl : closureIdeal ξ' R ⊆ closureIdeal ξ R) : ξ ≤ ξ' := by
  have hRξ' : R ≤ ξ' := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hξ'
  have hRξ : R ≤ ξ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hξ
  intro x hx
  obtain ⟨a, ha, s, hs, hsu, rfl⟩ := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hξ).2.2 x hx
  have hsu' : IsUnitIn ξ' s := by
    by_contra hn
    have : s ∈ closureIdeal ξ' R := ⟨hs, fun _ => ⟨hRξ' hs, hn⟩⟩
    exact ((hcl this).2 hRξ).2 hsu
  rw [div_eq_mul_inv]; exact mul_mem (hRξ' ha) hsu'.2.2

theorem eq_of_closureIdeal_eq {ξ' : Subalgebra k K} (hξ : ξ ∈ spec R) (hξ' : ξ' ∈ spec R) (hcl : closureIdeal ξ' R = closureIdeal ξ R) : ξ = ξ' :=
  le_antisymm (le_of_closureIdeal_subset hξ hξ' hcl.le) (le_of_closureIdeal_subset hξ' hξ hcl.ge)

theorem restrictResidue_mem_spanIn_residueImage (h : R ≤ ξ) (T : Set K) (hT : T ⊆ R) (T' : Set K')
    (hT' : ∀ t (ht : t ∈ R), t ∈ T → restrictResidue ρ h ⟨t, ht⟩ ∈ spanIn (residueImage ρ R) T') :
    ∀ x ∈ spanIn R T, ∃ hx : x ∈ R, restrictResidue ρ h ⟨x, hx⟩ ∈ spanIn (residueImage ρ R) T' := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨hT hx, hT' x _ hx⟩
  | zero => exact ⟨R.zero_mem, by rw [show (⟨0, R.zero_mem⟩ : R) = 0 from rfl, map_zero]; exact Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨h1, e1⟩ := hx; obtain ⟨h2, e2⟩ := hy
    refine ⟨R.add_mem h1 h2, ?_⟩
    rw [show (⟨x + y, R.add_mem h1 h2⟩ : R) = ⟨x, h1⟩ + ⟨y, h2⟩ from rfl, map_add]
    exact Submodule.add_mem _ e1 e2
  | smul s x _ hx =>
    obtain ⟨h1, e1⟩ := hx
    have hm : s • x ∈ R := by rw [Subalgebra.smul_def]; exact R.mul_mem s.2 h1
    refine ⟨hm, ?_⟩
    rw [show (⟨s • x, hm⟩ : R) = s * ⟨x, h1⟩ from Subtype.ext (Subalgebra.smul_def s x), map_mul]
    have := Submodule.smul_mem (Submodule.span (residueImage ρ R) T') (⟨_, restrictResidue_mem_residueImage h s⟩ : residueImage ρ R) e1
    rwa [Subalgebra.smul_def] at this

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties
