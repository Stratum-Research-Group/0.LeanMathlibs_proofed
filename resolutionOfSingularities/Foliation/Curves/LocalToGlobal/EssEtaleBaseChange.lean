import Foliation.Curves.Local.Uniformization.SubalgebraInterField
import Foliation.Algebra.EssentiallyEtaleTrans

set_option linter.style.haveILetI false

universe u v

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing Algebra

theorem essentiallyEtale_of_formallyEtale_of_essFiniteType {A X : Type u} [CommRing A] [CommRing X] [Algebra A X] [IsNoetherianRing A]
    [IsLocalRing X] [Algebra.EssFiniteType A X] [Algebra.FormallyEtale A X] : EssentiallyEtale A X := by
  let T := Algebra.EssFiniteType.subalgebra A X
  haveI : Algebra.FinitePresentation A T := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let Q : Ideal T := (maximalIdeal X).comap (algebraMap T X)
  haveI : Q.IsPrime := Ideal.comap_isPrime _ _
  have hM : Algebra.EssFiniteType.submonoid A X = Q.primeCompl := by
    ext t
    simp [Algebra.EssFiniteType.submonoid, Q, Ideal.primeCompl, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rfl
  haveI : IsLocalization.AtPrime X Q := by
    have h := Algebra.EssFiniteType.isLocalization A X
    rw [hM] at h
    exact h
  exact essentiallyEtale_of_isLocalization_formallyEtale Q

theorem essentiallyEtale_of_formallyUnramified_base {A A' X : Type u} [CommRing A] [CommRing A'] [CommRing X] [Algebra A A'] [Algebra A' X]
    [Algebra A X] [IsScalarTower A A' X] [IsNoetherianRing A'] [Algebra.FormallyUnramified A A']
    (h : EssentiallyEtale A X) : EssentiallyEtale A' X := by
  haveI : IsLocalRing X := Local.Uniformization.isLocalRing_of_essentiallyEtale h
  haveI : Algebra.EssFiniteType A X := Local.Uniformization.essFiniteType_of_essentiallyEtale h
  haveI : Algebra.FormallyEtale A X := Local.Uniformization.formallyEtale_of_essentiallyEtale h
  haveI : Algebra.EssFiniteType A' X := Algebra.EssFiniteType.of_comp A A' X
  haveI : Algebra.FormallyEtale A' X := Algebra.FormallyEtale.of_restrictScalars (R := A)
  exact essentiallyEtale_of_formallyEtale_of_essFiniteType

theorem essentiallyEtale_of_isLocalization_atPrime {A X : Type u} [CommRing A] [CommRing X] [Algebra A X] (q : Ideal A) [q.IsPrime]
    [IsLocalization.AtPrime X q] : EssentiallyEtale A X :=
  ⟨A, inferInstance, inferInstance, inferInstance, q, inferInstance,
    ⟨IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) X⟩⟩

theorem localIndEtale_of_algEquiv {P A B : Type u} [CommRing P] [CommRing A] [CommRing B] [Algebra P A] [Algebra P B]
    (h : LocalIndEtale P A) (e : A ≃ₐ[P] B) : LocalIndEtale P B := by
  obtain ⟨hl, ι, Rα, hdir, hcov, hR⟩ := h
  refine ⟨?_, ι, fun i => (Rα i).map e.toAlgHom, ?_, fun r => ?_, fun i => ⟨?_, ?_⟩⟩
  · have : algebraMap P B = (e : A →+* B).comp (algebraMap P A) := by
      ext x; simp
    rw [this]
    exact RingHom.isLocalHom_comp _ _
  · exact hdir.mono_comp _ fun _ _ h => Subalgebra.map_mono h
  · obtain ⟨i, hi⟩ := hcov (e.symm r)
    exact ⟨i, ⟨e.symm r, hi, by simp⟩⟩
  · refine ⟨fun x hx => ?_⟩
    obtain ⟨y, hy, hyx⟩ := x.2
    have hu : IsUnit (e.symm (x : B)) := hx.map e.symm
    have hy' : (e.symm (x : B)) = y := by rw [← hyx]; simp
    rw [hy'] at hu
    have hu2 : IsUnit (⟨y, hy⟩ : Rα i) := (hR i).1.map_nonunit _ hu
    have := hu2.map (e.subalgebraMap (Rα i)).toRingEquiv.toRingHom
    convert this using 1
    apply Subtype.ext
    rw [← hyx]
    rfl
  · exact Local.Uniformization.essentiallyEtale_of_algEquiv (hR i).2 (e.subalgebraMap (Rα i))

end Foliation.Curves.LocalToGlobal
