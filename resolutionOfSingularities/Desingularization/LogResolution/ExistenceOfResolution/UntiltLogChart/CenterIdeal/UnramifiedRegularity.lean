import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.UnramifiedRegularity
section

universe u v

open IsLocalRing

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.flat_of_formallySmooth_of_essFiniteType (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S] [IsNoetherianRing R]
    [Algebra.EssFiniteType R S] [Algebra.FormallySmooth R S] : Module.Flat R S := by
  classical
  set T := Algebra.EssFiniteType.subalgebra R S
  set M := Algebra.EssFiniteType.submonoid R S
  obtain ⟨k, φ, hφ⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := R) (S := T)).mp inferInstance
  set M' : Submonoid (MvPolynomial (Fin k) R) := M.comap φ.toRingHom
  let S' := Localization M'
  have : IsNoetherianRing S' := IsLocalization.isNoetherianRing M' S' inferInstance
  have : Module.Flat R S' := inferInstance
  let ψ : MvPolynomial (Fin k) R →ₐ[R] S := (IsScalarTower.toAlgHom R T S).comp φ
  have hu : ∀ y : M', IsUnit (ψ y) := fun y => y.2
  let g : S' →ₐ[R] S := IsLocalization.liftAlgHom (M := M') hu
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective M x
    obtain ⟨a', rfl⟩ := hφ a
    obtain ⟨m', hm'⟩ := hφ (m : T)
    have hm'M : m' ∈ M' := by
      show φ m' ∈ M
      rw [hm']; exact m.2
    refine ⟨IsLocalization.mk' S' a' (⟨m', hm'M⟩ : M'), ?_⟩
    show IsLocalization.lift hu (IsLocalization.mk' S' a' (⟨m', hm'M⟩ : M')) = _
    rw [IsLocalization.lift_mk'_spec]
    show algebraMap T S (φ a') = algebraMap T S (φ m') * _
    rw [hm', mul_comm, IsLocalization.mk'_spec]
  exact Algebra.FormallySmooth.flat_of_algHom_of_isNoetherianRing g hg

section
variable (P : Type u) (S : Type v) [CommRing P] [CommRing S] [Algebra P S] [Algebra.FormallyUnramified P S]
  [Algebra.EssFiniteType P S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.map_comap_eq_maximalIdeal_of_unramified (z : Ideal S) [z.IsPrime] :
    (z.comap (algebraMap P S)).map (algebraMap P (Localization.AtPrime z)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime z) := by
  set w := z.comap (algebraMap P S) with hw
  have : z.LiesOver w := ⟨rfl⟩
  let _ := Localization.AtPrime.algebraOfLiesOver w z
  exact ((Algebra.isUnramifiedAt_iff_map_eq P w z).1 inferInstance).2

variable [Module.Flat P S] [IsNoetherianRing P] [IsNoetherianRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.height_eq_height_comap_of_unramified (z : Ideal S) [z.IsPrime] :
    z.height = (z.comap (algebraMap P S)).height := by
  set w := z.comap (algebraMap P S) with hw
  have : z.LiesOver w := ⟨rfl⟩
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown w z]
  suffices h : (z.map (Ideal.Quotient.mk (w.map (algebraMap P S)))).height = 0 by rw [h, add_zero]
  have hU := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.map_comap_eq_maximalIdeal_of_unramified P S z
  have hle : w.map (algebraMap P S) ≤ z := Ideal.map_le_iff_le_comap.2 le_rfl
  have hzq : (z.map (Ideal.Quotient.mk (w.map (algebraMap P S)))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  rw [Ideal.height_eq_zero_iff]
  set J := w.map (algebraMap P S)
  refine ⟨⟨hzq, bot_le⟩, fun q hq hqz => ?_⟩
  have := hq.1
  have hq' : (q.comap (Ideal.Quotient.mk J)).IsPrime := Ideal.comap_isPrime _ _
  have hJq : J ≤ q.comap (Ideal.Quotient.mk J) := fun x hx => by
    simp [Ideal.Quotient.eq_zero_iff_mem.2 hx]
  have hq'z : q.comap (Ideal.Quotient.mk J) ≤ z := by
    intro x hx
    have : Ideal.Quotient.mk J x ∈ z.map (Ideal.Quotient.mk J) := hqz hx
    obtain ⟨y, hy, hxy⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 this
    have h3 : y - x ∈ J := Ideal.Quotient.eq.1 hxy
    have h4 := z.sub_mem hy (hle h3)
    simpa using h4
  have hzq' : z ≤ q.comap (Ideal.Quotient.mk J) := by
    intro x hx
    have h1 : algebraMap S (Localization.AtPrime z) x ∈ IsLocalRing.maximalIdeal _ := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ hx
    rw [← hU, IsScalarTower.algebraMap_eq P S (Localization.AtPrime z), ← Ideal.map_map] at h1
    have h2 := Ideal.map_mono (f := algebraMap S (Localization.AtPrime z)) hJq h1
    have hdis : Disjoint (z.primeCompl : Set S) (q.comap (Ideal.Quotient.mk J) : Set S) := by
      rw [Set.disjoint_left]
      intro a ha hb
      exact ha (hq'z hb)
    have h5 := IsLocalization.under_map_of_isPrime_disjoint z.primeCompl
      (Localization.AtPrime z) (I := q.comap (Ideal.Quotient.mk J)) hq' hdis
    rw [Ideal.under_def] at h5
    rwa [← Ideal.mem_comap, h5] at h2
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hy
  exact hzq' hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.isRegularLocalRing_localization_of_unramified (z : Ideal S) [z.IsPrime]
    (h : IsRegularLocalRing (Localization.AtPrime (z.comap (algebraMap P S)))) :
    IsRegularLocalRing (Localization.AtPrime z) := by
  set w := z.comap (algebraMap P S) with hw
  have hz : z.LiesOver w := ⟨rfl⟩
  let f := Localization.localRingHom w z (algebraMap P S) rfl
  have hmax : (IsLocalRing.maximalIdeal (Localization.AtPrime w)).map f =
      IsLocalRing.maximalIdeal (Localization.AtPrime z) := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.map_comap_eq_maximalIdeal_of_unramified P S z, ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map]
    congr 1
    ext x
    simp [f, Localization.localRingHom_to_map, ← IsScalarTower.algebraMap_apply]
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height z (Localization.AtPrime z), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.height_eq_height_comap_of_unramified P S z,
    ← IsLocalization.AtPrime.ringKrullDim_eq_height w (Localization.AtPrime w), ← hmax,
    ← IsRegularLocalRing.spanFinrank_maximalIdeal]
  exact_mod_cast Ideal.spanFinrank_map_le_of_fg f (IsNoetherian.noetherian _)

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.span_eq_top_iff_span_image_val_eq {R : Type*} [CommRing R] (I : Ideal R) (s : Set I) :
    Submodule.span R s = ⊤ ↔ Ideal.span (Subtype.val '' s) = I := by
  rw [← (Submodule.map_injective_of_injective I.injective_subtype).eq_iff, Submodule.map_span,
    Submodule.map_top, Submodule.range_subtype]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.linearIndependent_cotangent_map {A : Type u} {B : Type v} [CommRing A] [CommRing B] [IsRegularLocalRing A]
    [IsRegularLocalRing B] (f : A →+* B) (hmax : (maximalIdeal A).map f = maximalIdeal B)
    (hdim : ringKrullDim A = ringKrullDim B) {ι : Type*} (y : ι → A) (hy : ∀ i, y i ∈ maximalIdeal A)
    (hy' : ∀ i, f (y i) ∈ maximalIdeal B)
    (hli : LinearIndependent (ResidueField A) (fun i => (maximalIdeal A).toCotangent ⟨y i, hy i⟩)) :
    LinearIndependent (ResidueField B) (fun i => (maximalIdeal B).toCotangent ⟨f (y i), hy' i⟩) := by
  classical
  set vy := fun i => (maximalIdeal A).toCotangent ⟨y i, hy i⟩ with hvy
  have hinj : Function.Injective vy := hli.injective
  have hs : LinearIndepOn (ResidueField A) id (Set.range vy) := (linearIndepOn_id_range_iff hinj).mpr hli
  obtain ⟨b, -, hsb, hbt', hbli'⟩ := exists_linearIndepOn_extension hs (Set.subset_univ _)
  have hbli : LinearIndependent (ResidueField A) ((↑) : b → CotangentSpace A) := hbli'
  have hbt : (Set.univ : Set (CotangentSpace A)) ⊆ Submodule.span (ResidueField A) b := by
    simpa using hbt'
  have hsurj : Function.Surjective (maximalIdeal A).toCotangent := Ideal.toCotangent_surjective _
  let lift : CotangentSpace A → maximalIdeal A := fun v =>
    if h : ∃ i, vy i = v then ⟨y h.choose, hy _⟩ else (hsurj v).choose
  have hlift : ∀ v, (maximalIdeal A).toCotangent (lift v) = v := by
    intro v
    by_cases h : ∃ i, vy i = v
    · simp only [lift, dif_pos h]; exact h.choose_spec
    · simp only [lift, dif_neg h]; exact (hsurj v).choose_spec
  have hliftv : ∀ i, (lift (vy i) : A) = y i := by
    intro i
    have h : ∃ j, vy j = vy i := ⟨i, rfl⟩
    simp only [lift, dif_pos h]
    exact congrArg y (hinj h.choose_spec)
  have hspanA : Ideal.span (Subtype.val '' (lift '' b)) = maximalIdeal A := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.span_eq_top_iff_span_image_val_eq]
    apply CotangentSpace.span_image_eq_top_iff.mp
    rw [Set.image_image]
    simp only [hlift, Set.image_id']
    exact top_le_iff.mp (fun x _ => hbt (Set.mem_univ x))
  have hbfin : b.Finite := by
    have : Module.Finite (ResidueField A) (CotangentSpace A) := inferInstance
    exact LinearIndependent.setFinite hbli
  have := hbfin.fintype
  have hcardA : Fintype.card b = Module.finrank (ResidueField A) (CotangentSpace A) := by
    have hB := Module.Basis.mk hbli (by simpa using hbt)
    rw [Module.finrank_eq_card_basis hB]
  have hmemB : ∀ v : b, f (lift v) ∈ maximalIdeal B := fun v => by
    rw [← hmax]; exact Ideal.mem_map_of_mem _ (lift v).2
  let z : b → CotangentSpace B := fun v => (maximalIdeal B).toCotangent ⟨f (lift v), hmemB v⟩
  have hspanB : Submodule.span (ResidueField B) (Set.range z) = ⊤ := by
    have e : Set.range z = (maximalIdeal B).toCotangent '' Set.range (fun v : b => (⟨f (lift v), hmemB v⟩ :
        maximalIdeal B)) := by
      rw [← Set.range_comp]; rfl
    rw [e]
    apply CotangentSpace.span_image_eq_top_iff.mpr
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.span_eq_top_iff_span_image_val_eq]
    refine Eq.trans ?_ hmax
    conv_rhs => rw [← hspanA, Ideal.map_span]
    congr 1
    ext x
    simp
    intro w hw hwx hu
    subst hwx
    exact (IsLocalRing.mem_maximalIdeal _).mp (hmemB ⟨w, hw⟩) hu
  have hfr : Module.finrank (ResidueField A) (CotangentSpace A) =
      Module.finrank (ResidueField B) (CotangentSpace B) := by
    have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace A).mp inferInstance
    have h2 := (IsRegularLocalRing.iff_finrank_cotangentSpace B).mp inferInstance
    rw [hdim, ← h2] at h1
    exact_mod_cast h1
  have hzli : LinearIndependent (ResidueField B) z :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspanB.ge (hcardA.trans hfr)
  have hmap : ∀ i, vy i ∈ b := fun i => hsb ⟨i, rfl⟩
  have hcomp := hzli.comp (fun i => (⟨vy i, hmap i⟩ : b)) (fun i j h => hinj (congrArg Subtype.val h))
  convert hcomp using 2 with i
  simp only [Function.comp, z, hliftv]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.UnramifiedRegularity
