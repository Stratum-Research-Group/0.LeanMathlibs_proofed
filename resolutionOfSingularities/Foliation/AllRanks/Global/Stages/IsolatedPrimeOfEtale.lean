import Mathlib

namespace Foliation.AllRanks.Global.Stages

theorem exists_isolating_of_etale {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.Etale R S]
    (q : Ideal S) [q.IsPrime] :
    ∃ s ∉ q, ∀ q' : Ideal S, q'.IsPrime → q'.comap (algebraMap R S) = q.comap (algebraMap R S) → q' ≠ q → s ∈ q' := by
  haveI : Algebra.QuasiFinite R S := inferInstance
  haveI : Algebra.QuasiFiniteAt R q := inferInstance
  haveI : (q.comap (algebraMap R S)).IsPrime := Ideal.IsPrime.comap _
  haveI : q.LiesOver (q.comap (algebraMap R S)) := ⟨rfl⟩
  obtain ⟨s, hs, H⟩ := Ideal.exists_not_mem_forall_mem_of_ne_of_liesOver (q.comap (algebraMap R S)) q
  exact ⟨s, hs, fun q' hq' hc hne => H q' hq' hne ⟨hc.symm⟩⟩

end Foliation.AllRanks.Global.Stages
