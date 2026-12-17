import Foliation.AllRanks.Local.Slicing.SliceDataForLowerRank
import Foliation.AllRanks.Local.Slicing.SliceDerivationsGenerate
import Foliation.AllRanks.Local.Slicing.FreeStronglyGoodTransferIndEtale
import Foliation.Curves.LocalToGlobal.EssEtaleBaseChange
import Foliation.Algebra.EssentiallyEtaleTrans
import Foliation.Curves.Local.Uniformization.SubalgebraInterField
import Foliation.Algebra.SerreRegularityCriterion

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Algebra Curves.LocalToGlobal Slicing

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

abbrev primeBelow {A B : Subalgebra k E} (h : A ≤ B) (Q : Ideal B) : Ideal A := Q.comap (Subalgebra.inclusion h).toRingHom

theorem localizationAt_le_localizationAt_of_not_mem {A B : Subalgebra k E} (h : A ≤ B) (Q : Ideal B) (hQ : Q.IsPrime) {q : Ideal A} (hq : q.IsPrime)
    (hqQ : ∀ a : A, a ∉ q → (⟨a, h a.2⟩ : B) ∉ Q) : Statement.RationalCharts.localizationAt A q ≤ Statement.RationalCharts.localizationAt B Q := fun x hx => by
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff A q hq _).1 hx
  exact (mem_localizationAt_iff B Q hQ _).2 ⟨⟨a, h a.2⟩, ⟨b, h b.2⟩, hqQ b hb, rfl⟩

theorem inv_mem_localizationAt_primeBelow {A B : Subalgebra k E} (h : A ≤ B) (Q : Ideal B) (hQ : Q.IsPrime) {x : E}
    (hx : x ∈ Statement.RationalCharts.localizationAt A (primeBelow h Q)) (hi : x⁻¹ ∈ Statement.RationalCharts.localizationAt B Q) : x⁻¹ ∈ Statement.RationalCharts.localizationAt A (primeBelow h Q) := by
  haveI := hQ
  have hq : (primeBelow h Q).IsPrime := Ideal.comap_isPrime _ _
  by_cases h0 : x = 0
  · rw [h0, inv_zero]; exact zero_mem _
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff A _ hq _).1 hx
  obtain ⟨c, d, hd, he⟩ := (mem_localizationAt_iff B Q hQ _).1 hi
  have hb0 := coe_ne_zero_of_not_mem_prime A _ hq hb
  have hd0 := coe_ne_zero_of_not_mem_prime B Q hQ hd
  have ha0 : (a : E) ≠ 0 := fun h' => h0 (by rw [h', zero_div])
  refine (mem_localizationAt_iff A _ hq _).2 ⟨b, a, fun ha => ?_, by rw [inv_div]⟩
  have e : (⟨b, h b.2⟩ : B) * d = ⟨a, h a.2⟩ * c := Subtype.ext (by
    rw [inv_div, div_eq_div_iff ha0 hd0] at he
    push_cast; rw [he, mul_comm])
  exact (hQ.mem_or_mem (e ▸ Q.mul_mem_right c ha)).elim hb hd

theorem isUnit_of_inv_mem {A : Subalgebra k E} (x : A) (h0 : (x : E) ≠ 0) (hi : (x : E)⁻¹ ∈ A) : IsUnit x :=
  IsUnit.of_mul_eq_one (⟨_, hi⟩ : A) (Subtype.ext (mul_inv_cancel₀ h0))

theorem ne_zero_and_inv_mem_of_isUnit {A : Subalgebra k E} {x : A} (h : IsUnit x) : (x : E) ≠ 0 ∧ (x : E)⁻¹ ∈ A := by
  obtain ⟨v, hv⟩ := h.exists_right_inv
  have hv' : (x : E) * v = 1 := congrArg Subtype.val hv
  exact ⟨left_ne_zero_of_mul_eq_one hv', by rw [← eq_inv_of_mul_eq_one_right hv']; exact v.2⟩

theorem isLocalIndEtaleOver_localizationAt_primeBelow {P R : Subalgebra k E} (hPR : P ≤ R) [IsNoetherianRing P] (h : IsLocalIndEtaleOver P R)
    (Q : Ideal R) (hQ : Q.IsPrime) : IsLocalIndEtaleOver (Statement.RationalCharts.localizationAt P (primeBelow hPR Q)) (Statement.RationalCharts.localizationAt R Q) := by
  classical
  haveI := hQ
  letI iPR : Algebra P R := (Subalgebra.inclusion hPR).toRingHom.toAlgebra
  obtain ⟨_, -, ι, Rα, hdir, hcov, hR⟩ := h
  let Sα : ι → Subalgebra k E := fun i => ((Rα i).restrictScalars k).map R.val
  have hSR : ∀ i, Sα i ≤ R := by
    intro i x hx
    obtain ⟨y, -, rfl⟩ := Subalgebra.mem_map.1 hx
    exact y.2
  have hPS : ∀ i, P ≤ Sα i := fun i p hp =>
    Subalgebra.mem_map.2 ⟨⟨p, hPR hp⟩, (Rα i).algebraMap_mem (⟨p, hp⟩ : P), rfl⟩
  have hmemS : ∀ i (y : R), y ∈ Rα i → (y : E) ∈ Sα i := fun i y hy => Subalgebra.mem_map.2 ⟨y, hy, rfl⟩
  have hES : ∀ i, @EssentiallyEtale P (Sα i) _ _ (Subalgebra.inclusion (hPS i)).toRingHom.toAlgebra := by
    intro i
    letI : Algebra P (Sα i) := (Subalgebra.inclusion (hPS i)).toRingHom.toAlgebra
    have e : Rα i ≃ₐ[P] Sα i :=
      { toFun := fun x => ⟨((x : R) : E), hmemS i x x.2⟩
        invFun := fun y => ⟨⟨y, hSR i y.2⟩, by
          obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.1 y.2
          have : (⟨(y : E), hSR i y.2⟩ : R) = z := Subtype.ext hzy.symm
          rw [this]; exact hz⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    exact Curves.Local.Uniformization.essentiallyEtale_of_algEquiv (hR i).2 e
  have hq : (primeBelow hPR Q).IsPrime := Ideal.comap_isPrime _ _
  have hqi : ∀ i, (primeBelow (hSR i) Q).IsPrime := fun i => Ideal.comap_isPrime _ _
  let T : ι → Subalgebra k E := fun i => Statement.RationalCharts.localizationAt (Sα i) (primeBelow (hSR i) Q)
  have hTR : ∀ i, T i ≤ Statement.RationalCharts.localizationAt R Q := fun i => localizationAt_le_localizationAt_of_not_mem (hSR i) Q hQ (hqi i) fun _ h => h
  have hPT : ∀ i, Statement.RationalCharts.localizationAt P (primeBelow hPR Q) ≤ T i := fun i => localizationAt_le_localizationAt_of_not_mem (hPS i) _ (hqi i) hq fun _ h => h
  have hle : Statement.RationalCharts.localizationAt P (primeBelow hPR Q) ≤ Statement.RationalCharts.localizationAt R Q := localizationAt_le_localizationAt_of_not_mem hPR Q hQ hq fun _ h => h
  letI iPl : Algebra P (Statement.RationalCharts.localizationAt P (primeBelow hPR Q)) := (Subalgebra.inclusion (le_localizationAt P _ hq)).toRingHom.toAlgebra
  haveI hlocP := isLocalization_localizationAt P _ hq
  haveI : Algebra.FormallyEtale P (Statement.RationalCharts.localizationAt P (primeBelow hPR Q)) :=
    Algebra.FormallyEtale.of_isLocalization (primeBelow hPR Q).primeCompl
  haveI : IsNoetherianRing (Statement.RationalCharts.localizationAt P (primeBelow hPR Q)) :=
    IsLocalization.isNoetherianRing (primeBelow hPR Q).primeCompl _ inferInstance
  have hET : ∀ i, @EssentiallyEtale (Statement.RationalCharts.localizationAt P (primeBelow hPR Q)) (T i) _ _ (Subalgebra.inclusion (hPT i)).toRingHom.toAlgebra := by
    intro i
    letI iST : Algebra (Sα i) (T i) := (Subalgebra.inclusion (le_localizationAt (Sα i) _ (hqi i))).toRingHom.toAlgebra
    haveI := hqi i
    haveI : IsLocalization.AtPrime (T i) (primeBelow (hSR i) Q) := isLocalization_localizationAt _ _ (hqi i)
    have h1 : EssentiallyEtale (Sα i) (T i) := essentiallyEtale_of_isLocalization_atPrime (primeBelow (hSR i) Q)
    letI iPS : Algebra P (Sα i) := (Subalgebra.inclusion (hPS i)).toRingHom.toAlgebra
    letI iPT : Algebra P (T i) := (Subalgebra.inclusion ((le_localizationAt P _ hq).trans (hPT i))).toRingHom.toAlgebra
    haveI : IsScalarTower P (Sα i) (T i) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have h2 : EssentiallyEtale P (T i) := essentiallyEtaleTrans P (Sα i) (T i) (hES i) h1
    letI ilT : Algebra (Statement.RationalCharts.localizationAt P (primeBelow hPR Q)) (T i) := (Subalgebra.inclusion (hPT i)).toRingHom.toAlgebra
    haveI : IsScalarTower P (Statement.RationalCharts.localizationAt P (primeBelow hPR Q)) (T i) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact essentiallyEtale_of_formallyUnramified_base h2
  letI iPR' : Algebra (Statement.RationalCharts.localizationAt P (primeBelow hPR Q)) (Statement.RationalCharts.localizationAt R Q) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  let Rα' : ι → Subalgebra (Statement.RationalCharts.localizationAt P (primeBelow hPR Q)) (Statement.RationalCharts.localizationAt R Q) := fun i =>
    { carrier := {x | (x : E) ∈ T i}
      mul_mem' := fun hx hy => (T i).mul_mem hx hy
      add_mem' := fun hx hy => (T i).add_mem hx hy
      algebraMap_mem' := fun p => hPT i p.2 }
  have hmono : ∀ i j, Rα i ≤ Rα j → Rα' i ≤ Rα' j := by
    intro i j hij x hx
    have hS : Sα i ≤ Sα j := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.1 hy
      exact hmemS j z (hij hz)
    exact localizationAt_le_localizationAt_of_not_mem hS _ (hqi j) (hqi i) (fun _ h => h) hx
  refine ⟨hle, ⟨fun x hx => ?_⟩, ι, Rα', ?_, ?_, fun i => ⟨⟨fun x hx => ?_⟩, ?_⟩⟩
  · obtain ⟨h0, hi⟩ := ne_zero_and_inv_mem_of_isUnit hx
    exact isUnit_of_inv_mem x h0 (inv_mem_localizationAt_primeBelow hPR Q hQ x.2 hi)
  · intro i j
    obtain ⟨l, hil, hjl⟩ := hdir i j
    exact ⟨l, hmono i l hil, hmono j l hjl⟩
  · intro r
    obtain ⟨a, b, hb, hr⟩ := (mem_localizationAt_iff R Q hQ _).1 r.2
    obtain ⟨i, hi⟩ := hcov a
    obtain ⟨j, hj⟩ := hcov b
    obtain ⟨l, hil, hjl⟩ := hdir i j
    exact ⟨l, (mem_localizationAt_iff _ _ (hqi l) _).2 ⟨⟨a, hmemS l _ (hil hi)⟩, ⟨b, hmemS l _ (hjl hj)⟩, hb, hr⟩⟩
  · obtain ⟨h0, hi⟩ := ne_zero_and_inv_mem_of_isUnit hx
    have hinv := inv_mem_localizationAt_primeBelow (hSR i) Q hQ x.2 hi
    exact IsUnit.of_mul_eq_one (⟨⟨_, hTR i hinv⟩, hinv⟩ : Rα' i) (Subtype.ext (Subtype.ext (mul_inv_cancel₀ h0)))
  · letI ilT : Algebra (Statement.RationalCharts.localizationAt P (primeBelow hPR Q)) (T i) := (Subalgebra.inclusion (hPT i)).toRingHom.toAlgebra
    have e : T i ≃ₐ[Statement.RationalCharts.localizationAt P (primeBelow hPR Q)] Rα' i :=
      { toFun := fun t => ⟨⟨t, hTR i t.2⟩, t.2⟩
        invFun := fun x => ⟨x, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    exact Curves.Local.Uniformization.essentiallyEtale_of_algEquiv (hET i) e

theorem isRegularLocalRing_localizationAt (A : Subalgebra k E) [IsRegularLocalRing A] (q : Ideal A) (hq : q.IsPrime) :
    IsRegularLocalRing (Statement.RationalCharts.localizationAt A q) := by
  haveI := hq
  haveI := isRegularRing_of_isRegularLocalRing A
  haveI : IsRegularLocalRing (Localization.AtPrime q) := IsRegularRing.isRegularLocalRing_localization q
  letI := (Subalgebra.inclusion (le_localizationAt A q hq)).toRingHom.toAlgebra
  haveI := isLocalization_localizationAt A q hq
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (Statement.RationalCharts.localizationAt A q)).toRingEquiv

theorem essFiniteType_localizationAt (A : Subalgebra k E) [Algebra.EssFiniteType k A] (q : Ideal A) (hq : q.IsPrime) :
    Algebra.EssFiniteType k (Statement.RationalCharts.localizationAt A q) := by
  haveI := hq
  letI := (Subalgebra.inclusion (le_localizationAt A q hq)).toRingHom.toAlgebra
  haveI := isLocalization_localizationAt A q hq
  haveI : IsScalarTower k A (Statement.RationalCharts.localizationAt A q) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.EssFiniteType A (Statement.RationalCharts.localizationAt A q) := Algebra.EssFiniteType.of_isLocalization _ q.primeCompl
  exact Algebra.EssFiniteType.comp k A _

theorem gg_of_gg_isLocalIndEtaleOver [CharZero k] {K : IntermediateField k E} [Algebra.IsAlgebraic K E] {F : Submodule K (Derivation k K K)}
    (hF : ∀ X ∈ F, ∀ Y ∈ F, ⁅X, Y⁆ ∈ F) {S T : Subalgebra k E} (hST : S ≤ T) (hind : IsLocalIndEtaleOver S T)
    [IsRegularLocalRing S] [IsLocalRing T] [Algebra.EssFiniteType k S]
    (hfrac : ∀ x ∈ K, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b) {r : ℕ} (x : Fin r → S) (x' : Fin r → T)
    (hx : ∀ i, (x' i : E) = x i) (hGG : IsFreeStronglyGoodAt K F S x) : IsFreeStronglyGoodAt K F T x' := by
  classical
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff k S).1 inferInstance
  let g : Fin σ.card → S := fun l => (σ.equivFin.symm l : S)
  have hrg : Set.range g = (σ : Set S) := by
    ext z
    constructor
    · rintro ⟨l, rfl⟩; exact (σ.equivFin.symm l).2
    · intro hz; exact ⟨σ.equivFin ⟨z, hz⟩, by simp [g]⟩
  rw [← hrg] at hσ
  let co := logCoordinates (k := k) (fun l => ((g l : S) : E)) (fun i => (x i : E))
  have huniq : ∀ θ : Derivation k E E, (∀ s ∈ S, θ s = 0) → θ = 0 := derivation_eq_zero_of_vanish_on_subalgebra K S hfrac
  have hzero : ∀ η : Derivation k E E, co η = 0 → η = 0 := by
    intro η h0
    have hg0 : ∀ l, η ((g l : S) : E) = 0 := fun l => by
      have := congrFun h0 (Fin.castAdd _ l); rwa [logCoordinates_castAdd] at this
    exact huniq η fun s hs => derivation_eq_zero_of_localization_generators (A := S) (Set.range g) hσ (η.compAlgebraMap S)
      (by rintro _ ⟨l, rfl⟩; exact hg0 l) ⟨s, hs⟩
  let L : Subfield E := (fractionIntermediateField S).toSubfield
  have hOL : ∀ z ∈ S, z ∈ L := fun z hz => ⟨z, hz, 1, one_mem _, one_ne_zero, by simp⟩
  refine gg_of_isLocalIndEtaleOver_coordinates hx co hST hind
    (fun η => isLogDerivationOver_iff_logCoordinates le_rfl g hσ _ (fun i => (x i).2) η id)
    (fun η => isLogDerivationOver_iff_logCoordinates hST g hσ _ (fun i => hST (x i).2) η (derivation_mapsTo_of_isLocalIndEtaleOver_of_mapsTo_into hind))
    (fun θ h s _ => by rw [hzero θ h]; rfl) huniq L hOL (fun z hz => hz) ?_ (fun θ h η h' => lie_mem_extendedFoliation hF h h') hGG
  rintro η ⟨Dd, -, hη⟩
  have hηK : ∀ a ∈ K, η a ∈ L := fun a ha => by rw [hη ⟨a, ha⟩]; exact hfrac _ (Dd ⟨a, ha⟩).2
  have hval : ∀ z ∈ S, η z ∈ L := fun z hz =>
    derivation_mem_subfield_of_isIntegral K L hfrac η hηK (hOL z hz) (Algebra.IsAlgebraic.isAlgebraic (R := K) z).isIntegral
  intro n
  refine Fin.addCases (fun l => ?_) (fun i => ?_) n
  · rw [logCoordinates_castAdd]; exact hval _ (g l).2
  · rw [logCoordinates_natAdd]
    exact L.mul_mem (L.inv_mem (hOL _ (x i).2)) (hval _ (x i).2)

end Foliation.AllRanks.Local.Slicing
