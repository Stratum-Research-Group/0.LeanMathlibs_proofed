import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GradedEtalePresentation
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularQuotientOfLinearIndependent
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation

open IsLocalRing

section
variable {R : Type*} [CommRing R] [IsLocalRing R]

noncomputable def cotangentClass (a : R) : CotangentSpace R :=
  open Classical in if h : a ∈ maximalIdeal R then (maximalIdeal R).toCotangent ⟨a, h⟩ else 0

theorem cotangentClass_of_mem {a : R} (h : a ∈ maximalIdeal R) : cotangentClass a = (maximalIdeal R).toCotangent ⟨a, h⟩ := by
  simp [cotangentClass, h]

theorem span_eq_maximalIdeal_iff_span_cotangentClass_eq_top [IsNoetherianRing R] (T : Set R) (hT : T ⊆ maximalIdeal R) :
    Ideal.span T = maximalIdeal R ↔ Submodule.span (ResidueField R) (cotangentClass '' T) = ⊤ := by
  set s : Set (maximalIdeal R) := Subtype.val ⁻¹' T
  have himg : (maximalIdeal R).toCotangent '' s = cotangentClass '' T := by
    ext v; constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, cotangentClass_of_mem a.2⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, hT ha⟩, ha, (cotangentClass_of_mem (hT ha)).symm⟩
  rw [← himg, CotangentSpace.span_image_eq_top_iff]
  have hsT : ((maximalIdeal R).subtype '' s) = T := by
    ext a; constructor
    · rintro ⟨b, hb, rfl⟩; exact hb
    · intro ha; exact ⟨⟨a, hT ha⟩, ha, rfl⟩
  have e1 : (Submodule.span R s).map (maximalIdeal R).subtype = Ideal.span T := by
    rw [Submodule.map_span, hsT]
  have e2 : (⊤ : Submodule R (maximalIdeal R)).map (maximalIdeal R).subtype = maximalIdeal R := by
    rw [Submodule.map_top, Submodule.range_subtype]
  constructor
  · intro h
    apply Submodule.map_injective_of_injective (f := (maximalIdeal R).subtype) (Submodule.injective_subtype _)
    rw [e1, e2]; exact h
  · intro h; rw [← e1, h, e2]

variable [IsNoetherianRing R]

theorem isRegularLocalRing_of_span_eq_maximalIdeal {m : ℕ} (x : Fin m → R) (hmax : Ideal.span (Set.range x) = maximalIdeal R)
    (hdim : ringKrullDim R = m) :
    IsRegularLocalRing R ∧ ∃ hx : ∀ i, x i ∈ maximalIdeal R,
      LinearIndependent (ResidueField R) (fun i => (maximalIdeal R).toCotangent ⟨x i, hx i⟩) := by
  have hx : ∀ i, x i ∈ maximalIdeal R := fun i => hmax ▸ Ideal.subset_span ⟨i, rfl⟩
  have hsf : (maximalIdeal R).spanFinrank ≤ m := by
    rw [← hmax]
    have h1 := Submodule.spanFinrank_span_le_encard (R := R) (Set.range x)
    have h2 : (Set.range x).encard ≤ m := by
      rw [← Set.image_univ]
      exact (Set.encard_image_le _ _).trans (by simp [Set.encard_univ])
    exact_mod_cast h1.trans h2
  have hreg : IsRegularLocalRing R := IsRegularLocalRing.of_spanFinrank_maximalIdeal_le R (by
    rw [hdim]; exact_mod_cast hsf)
  refine ⟨hreg, hx, ?_⟩
  have hsm : (maximalIdeal R).spanFinrank = m := by
    have := hreg.spanFinrank_maximalIdeal
    rw [hdim] at this; exact_mod_cast this
  have hfr : Module.finrank (ResidueField R) (CotangentSpace R) = m := by
    rw [← IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, hsm]
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · have hT : Set.range x ⊆ maximalIdeal R := by rintro _ ⟨i, rfl⟩; exact hx i
    have := (span_eq_maximalIdeal_iff_span_cotangentClass_eq_top (Set.range x) hT).1 hmax
    rw [← this, ← Set.range_comp]
    apply le_of_eq; congr 2; funext i; exact cotangentClass_of_mem (hx i)
  · simp [hfr]

theorem isPrime_span_singleton_of_toCotangent_ne_zero [IsRegularLocalRing R] (r : R) (hr : r ∈ maximalIdeal R)
    (h0 : (maximalIdeal R).toCotangent ⟨r, hr⟩ ≠ 0) : (Ideal.span {r}).IsPrime := by
  obtain ⟨_, _⟩ := Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.exists_isRegularLocalRing_quotient_span_of_linearIndependent (B := R) (σ := Unit) (fun _ => r) (fun _ => hr)
    (linearIndependent_unique_iff.2 h0)
  have hd : IsDomain (R ⧸ Ideal.span (Set.range fun _ : Unit => r)) :=
    Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain_of_spanFinrank_le _ _ le_rfl
  have e : Ideal.span (Set.range fun _ : Unit => r) = Ideal.span {r} := by rw [Set.range_const]
  rw [e] at hd
  exact (Ideal.Quotient.isDomain_iff_prime _).mp hd

theorem not_mem_span_singleton_of_linearIndependent_cotangent {m : ℕ} (x : Fin m → R) (hx : ∀ i, x i ∈ maximalIdeal R)
    (hli : LinearIndependent (ResidueField R) (fun i => (maximalIdeal R).toCotangent ⟨x i, hx i⟩))
    {i l : Fin m} (hil : l ≠ i) : x l ∉ Ideal.span {x i} := by
  intro h
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h
  have e : (maximalIdeal R).toCotangent ⟨x l, hx l⟩ =
      residue R c • (maximalIdeal R).toCotangent ⟨x i, hx i⟩ := by
    rw [show residue R c = algebraMap R (ResidueField R) c from rfl, algebraMap_smul, ← map_smul]
    congr 1; ext; simp [← hc]
  have := Fintype.linearIndependent_iff.1 hli (Pi.single l 1 - Pi.single i (residue R c)) (by
    simp [sub_smul, Finset.sum_sub_distrib, Pi.single_apply, e])
  have := this l
  simp [hil] at this

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation
