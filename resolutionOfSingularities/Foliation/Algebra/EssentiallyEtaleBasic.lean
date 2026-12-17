import Foliation.Curves.Local.Uniformization.SubalgebraInterField

universe u v

namespace Foliation.Algebra

lemma flat_of_essentiallyEtale {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (h : EssentiallyEtale A B) : Module.Flat A B := by
  obtain ⟨E, _, _, hE, q, _, ⟨e⟩⟩ := h
  have : Module.Flat A (Localization.AtPrime q) := Module.Flat.trans A E _
  exact Module.Flat.of_linearEquiv e.symm.toLinearEquiv

lemma isNoetherianRing_of_essentiallyEtale {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] (h : EssentiallyEtale A B) : IsNoetherianRing B := by
  obtain ⟨E, _, _, hE, q, _, ⟨e⟩⟩ := h
  have : IsNoetherianRing E := Algebra.FiniteType.isNoetherianRing A E
  have : IsNoetherianRing (Localization.AtPrime q) :=
    IsLocalization.isNoetherianRing q.primeCompl _ inferInstance
  exact isNoetherianRing_of_ringEquiv _ e.toRingEquiv

lemma exists_forall_mem_of_directed_subalgebras {P : Type u} {R : Type v} [CommRing P] [CommRing R]
    [Algebra P R] {ι : Type v} (Rα : ι → Subalgebra P R) (hdir : Directed (· ≤ ·) Rα)
    (hcov : ∀ r : R, ∃ i, r ∈ Rα i) (s : Finset R) : ∃ i, ∀ r ∈ s, r ∈ Rα i := by
  classical
  induction s using Finset.induction_on with
  | empty => obtain ⟨i, -⟩ := hcov 0; exact ⟨i, by simp⟩
  | insert a s _ ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hj⟩ := hcov a
    obtain ⟨k, hik, hjk⟩ := hdir i j
    refine ⟨k, fun r hr => ?_⟩
    rcases Finset.mem_insert.1 hr with rfl | hr
    · exact hjk hj
    · exact hik (hi r hr)

lemma flat_of_localIndEtale {P : Type u} {R : Type v} [CommRing P] [CommRing R] [Algebra P R]
    (h : LocalIndEtale P R) : Module.Flat P R := by
  classical
  obtain ⟨-, ι, Rα, hdir, hcov, hα⟩ := h
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hfx => ?_
  obtain ⟨i, hi⟩ := exists_forall_mem_of_directed_subalgebras Rα hdir hcov (Finset.univ.image x)
  have hx : ∀ j, x j ∈ Rα i := fun j => hi _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let x' : Fin l → Rα i := fun j => ⟨x j, hx j⟩
  have hsum : ∑ j, f j • x' j = 0 := by
    apply Subtype.ext
    simpa [x'] using hfx
  have : Module.Flat P (Rα i) := flat_of_essentiallyEtale (hα i).2
  obtain ⟨k, a, y, hy, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hsum
  refine ⟨k, a, fun j => (y j : R), fun j => ?_, ha⟩
  have := congrArg Subtype.val (hy j)
  simpa [x'] using this

end Foliation.Algebra
