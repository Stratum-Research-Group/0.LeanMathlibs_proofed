import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TowerBaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Set
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem mem_mapToExtensionField {A : Subalgebra k K} {y : K'} :
    y ∈ mapToExtensionField (K' := K') A ↔ ∃ x ∈ A, algebraMap K K' x = y := by
  unfold mapToExtensionField; rw [Subalgebra.mem_map]; simp only [IsScalarTower.coe_toAlgHom']

theorem algebraMap_mem_mapToExtensionField_iff {A : Subalgebra k K} {x : K} : algebraMap K K' x ∈ mapToExtensionField (K' := K') A ↔ x ∈ A := by
  rw [mem_mapToExtensionField]; constructor
  · rintro ⟨y, hy, he⟩; rwa [(algebraMap K K').injective he] at hy
  · intro hx; exact ⟨x, hx, rfl⟩

theorem mem_comapBase {R' : Subalgebra k K'} {x : K} : x ∈ comapBase (K := K) R' ↔ algebraMap K K' x ∈ R' := by
  unfold comapBase; rw [Subalgebra.mem_comap]; simp only [IsScalarTower.coe_toAlgHom']

theorem comapBase_mapToExtensionField (A : Subalgebra k K) : comapBase (K := K) (mapToExtensionField (K' := K') A) = A := by
  ext x; rw [mem_comapBase, algebraMap_mem_mapToExtensionField_iff]

theorem mapToExtensionField_le_iff {A : Subalgebra k K} {R' : Subalgebra k K'} : mapToExtensionField (K' := K') A ≤ R' ↔ A ≤ comapBase R' := by
  constructor
  · intro h x hx; rw [mem_comapBase]; exact h (algebraMap_mem_mapToExtensionField_iff.2 hx)
  · intro h y hy; obtain ⟨x, hx, rfl⟩ := mem_mapToExtensionField.1 hy; exact mem_comapBase.1 (h hx)

theorem isUnitIn_mapToExtensionField_algebraMap_iff {A : Subalgebra k K} {x : K} : IsUnitIn (mapToExtensionField (K' := K') A) (algebraMap K K' x) ↔ IsUnitIn A x := by
  unfold IsUnitIn; rw [← map_inv₀, algebraMap_mem_mapToExtensionField_iff, algebraMap_mem_mapToExtensionField_iff, (algebraMap K K').injective.ne_iff' (map_zero _)]

theorem restrictToSubfield_isCentredAt_iff {w' : LocalSeminorm k K'} {R : Subalgebra k K} : (restrictToSubfield (K := K) w').IsCentredAt R ↔ w'.IsCentredAt (mapToExtensionField R) := by
  unfold LocalSeminorm.IsCentredAt
  constructor
  · rintro ⟨hle, hf⟩
    refine ⟨mapToExtensionField_le_iff.2 hle, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_mapToExtensionField.1 hy
    rw [isUnitIn_mapToExtensionField_algebraMap_iff]; exact hf x hx
  · rintro ⟨hle, hf⟩
    refine ⟨mapToExtensionField_le_iff.1 hle, fun x hx => ?_⟩
    have := hf _ (algebraMap_mem_mapToExtensionField_iff.2 hx); rw [isUnitIn_mapToExtensionField_algebraMap_iff] at this; exact this

theorem restrictToSubfield_apply (w' : LocalSeminorm k K') (x : K) : (restrictToSubfield (K := K) w').v x = w'.v (algebraMap K K' x) := rfl
theorem restrictToSubfield_point (w' : LocalSeminorm k K') : (restrictToSubfield (K := K) w').R = comapBase w'.R := rfl

theorem spanIn_mapToExtensionField_image (R : Subalgebra k K) (S : Set K) :
    spanIn (mapToExtensionField (K' := K') R) (algebraMap K K' '' S) = algebraMap K K' '' spanIn R S := by
  ext y; constructor
  · intro hy
    change y ∈ Submodule.span (mapToExtensionField (K' := K') R) (algebraMap K K' '' S) at hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨x, hx, rfl⟩ := hy; exact ⟨x, Submodule.subset_span hx, rfl⟩
    | zero => exact ⟨0, Submodule.zero_mem _, map_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨z, hz, rfl⟩ := hb
      exact ⟨x + z, Submodule.add_mem _ hx hz, map_add _ _ _⟩
    | smul r a _ ha =>
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨c, hc, hce⟩ := mem_mapToExtensionField.1 r.2
      refine ⟨c * x, ?_, ?_⟩
      · have : (⟨c, hc⟩ : R) • x ∈ Submodule.span R S := Submodule.smul_mem _ _ hx
        exact this
      · rw [map_mul, hce]; rfl
  · rintro ⟨x, hx, rfl⟩
    change x ∈ Submodule.span R S at hx
    change algebraMap K K' x ∈ Submodule.span (mapToExtensionField (K' := K') R) (algebraMap K K' '' S)
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul r a _ ha =>
      have : (⟨algebraMap K K' r, algebraMap_mem_mapToExtensionField_iff.2 r.2⟩ : mapToExtensionField (K' := K') R) • algebraMap K K' a ∈
          Submodule.span (mapToExtensionField (K' := K') R) (algebraMap K K' '' S) := Submodule.smul_mem _ _ ha
      have e : algebraMap K K' (r • a) = (⟨algebraMap K K' r, algebraMap_mem_mapToExtensionField_iff.2 r.2⟩ : mapToExtensionField (K' := K') R) •
          algebraMap K K' a := by
        change algebraMap K K' ((r : K) * a) = algebraMap K K' r * algebraMap K K' a; rw [map_mul]
      rw [e]; exact this

theorem pullToExtension_mapToExtensionField (X : PointSpace k K) (J : IdealSheaf k K) (R : Subalgebra k K) :
    pullToExtension (K' := K') X J (mapToExtensionField R) = algebraMap K K' '' pullback X J R := by
  unfold pullToExtension pullback; rw [comapBase_mapToExtensionField, spanIn_mapToExtensionField_image]

theorem idealNorm_image_mapToExtensionField (W : PointSpace k K) (J : IdealSheaf k K) (J' : IdealSheaf k K') (hJ : ∀ R ∈ W, J' (mapToExtensionField R) = algebraMap K K' '' J R)
    (w' : LocalSeminorm k K') : idealNorm ((fun A => mapToExtensionField (K' := K') A) '' W) J' w' = idealNorm W J (restrictToSubfield (K := K) w') := by
  unfold idealNorm; congr 1; ext t; constructor
  · rintro ⟨R', ⟨R, hR, rfl⟩, hc, f, hf, rfl⟩
    rw [hJ R hR] at hf; obtain ⟨g, hg, rfl⟩ := hf
    exact ⟨R, hR, restrictToSubfield_isCentredAt_iff.2 hc, g, hg, rfl⟩
  · rintro ⟨R, hR, hc, g, hg, rfl⟩
    refine ⟨mapToExtensionField R, ⟨R, hR, rfl⟩, restrictToSubfield_isCentredAt_iff.1 hc, algebraMap K K' g, ?_, rfl⟩
    rw [hJ R hR]; exact ⟨g, hg, rfl⟩

theorem idealNorm_pullToExtension (W X : PointSpace k K) (J : IdealSheaf k K) (w' : LocalSeminorm k K') :
    idealNorm ((fun A => mapToExtensionField (K' := K') A) '' W) (pullToExtension X J) w' = idealNorm W (pullback X J) (restrictToSubfield (K := K) w') :=
  idealNorm_image_mapToExtensionField W (pullback X J) _ (fun R _ => pullToExtension_mapToExtensionField X J R) w'

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem mapToExtensionField_comapBase (hs : Function.Surjective (algebraMap K K')) (R' : Subalgebra k K') :
    mapToExtensionField (K' := K') (comapBase (K := K) R') = R' := by
  ext y; obtain ⟨x, rfl⟩ := hs y; rw [algebraMap_mem_mapToExtensionField_iff, mem_comapBase]

theorem one_mem_image_algebraMap_iff {S : Set K} : (1 : K') ∈ algebraMap K K' '' S ↔ (1 : K) ∈ S := by
  constructor
  · rintro ⟨x, hx, he⟩
    rwa [show x = 1 from (algebraMap K K').injective (he.trans (map_one _).symm)] at hx
  · intro h; exact ⟨1, h, map_one _⟩

noncomputable def invAlgebraMap (hb : Function.Bijective (algebraMap K K')) : K' → K :=
  (RingEquiv.ofBijective (algebraMap K K') hb).symm

theorem algebraMap_invAlgebraMap (hb : Function.Bijective (algebraMap K K')) (y : K') : algebraMap K K' (invAlgebraMap hb y) = y :=
  (RingEquiv.ofBijective (algebraMap K K') hb).apply_symm_apply y

theorem invAlgebraMap_algebraMap (hb : Function.Bijective (algebraMap K K')) (x : K) : invAlgebraMap hb (algebraMap K K' x) = x :=
  (RingEquiv.ofBijective (algebraMap K K') hb).symm_apply_apply x

theorem invAlgebraMap_mul (hb : Function.Bijective (algebraMap K K')) (x y : K') : invAlgebraMap hb (x * y) = invAlgebraMap hb x * invAlgebraMap hb y :=
  map_mul (RingEquiv.ofBijective (algebraMap K K') hb).symm x y

theorem invAlgebraMap_add (hb : Function.Bijective (algebraMap K K')) (x y : K') : invAlgebraMap hb (x + y) = invAlgebraMap hb x + invAlgebraMap hb y :=
  map_add (RingEquiv.ofBijective (algebraMap K K') hb).symm x y

theorem invAlgebraMap_one (hb : Function.Bijective (algebraMap K K')) : invAlgebraMap hb (1 : K') = 1 :=
  map_one (RingEquiv.ofBijective (algebraMap K K') hb).symm

theorem mem_mapToExtensionField_iff_invAlgebraMap_mem (hb : Function.Bijective (algebraMap K K')) {A : Subalgebra k K} {y : K'} :
    y ∈ mapToExtensionField (K' := K') A ↔ invAlgebraMap hb y ∈ A := by
  conv_lhs => rw [← algebraMap_invAlgebraMap hb y]
  exact algebraMap_mem_mapToExtensionField_iff

theorem isUnitIn_mapToExtensionField_iff (hb : Function.Bijective (algebraMap K K')) {A : Subalgebra k K} {y : K'} :
    IsUnitIn (mapToExtensionField (K' := K') A) y ↔ IsUnitIn A (invAlgebraMap hb y) := by
  conv_lhs => rw [← algebraMap_invAlgebraMap hb y]
  exact isUnitIn_mapToExtensionField_algebraMap_iff

noncomputable def liftLocalSeminorm (hb : Function.Bijective (algebraMap K K')) (w : LocalSeminorm k K) : LocalSeminorm k K' where
  R := mapToExtensionField w.R
  v y := w.v (invAlgebraMap hb y)
  junk y hy := w.junk _ (fun h => hy ((mem_mapToExtensionField_iff_invAlgebraMap_mem hb).2 h))
  nonneg y := w.nonneg _
  one := by rw [invAlgebraMap_one]; exact w.one
  mul x hx y hy := by
    rw [invAlgebraMap_mul]; exact w.mul _ ((mem_mapToExtensionField_iff_invAlgebraMap_mem hb).1 hx) _ ((mem_mapToExtensionField_iff_invAlgebraMap_mem hb).1 hy)
  add x hx y hy := by
    rw [invAlgebraMap_add]; exact w.add _ ((mem_mapToExtensionField_iff_invAlgebraMap_mem hb).1 hx) _ ((mem_mapToExtensionField_iff_invAlgebraMap_mem hb).1 hy)
  triv c := by rw [IsScalarTower.algebraMap_apply k K K', invAlgebraMap_algebraMap]; exact w.triv c
  supp x hx := by rw [isUnitIn_mapToExtensionField_iff hb]; exact w.supp _ ((mem_mapToExtensionField_iff_invAlgebraMap_mem hb).1 hx)

theorem liftLocalSeminorm_point (hb : Function.Bijective (algebraMap K K')) (w : LocalSeminorm k K) : (liftLocalSeminorm hb w).R = mapToExtensionField w.R := rfl
theorem liftLocalSeminorm_apply (hb : Function.Bijective (algebraMap K K')) (w : LocalSeminorm k K) (y : K') :
    (liftLocalSeminorm hb w).v y = w.v (invAlgebraMap hb y) := rfl

theorem localSeminorm_ext {L : Type u} [Field L] [Algebra k L] {w₁ w₂ : LocalSeminorm k L} (hR : w₁.R = w₂.R) (hv : w₁.v = w₂.v) :
    w₁ = w₂ := by
  cases w₁; cases w₂; simp only at hR hv; subst hR; subst hv; rfl

theorem restrictToSubfield_liftLocalSeminorm (hb : Function.Bijective (algebraMap K K')) (w : LocalSeminorm k K) : restrictToSubfield (K := K) (liftLocalSeminorm hb w) = w :=
  localSeminorm_ext (comapBase_mapToExtensionField w.R) (funext fun x => by rw [restrictToSubfield_apply, liftLocalSeminorm_apply, invAlgebraMap_algebraMap])

theorem liftLocalSeminorm_restrictToSubfield (hb : Function.Bijective (algebraMap K K')) (w' : LocalSeminorm k K') : liftLocalSeminorm hb (restrictToSubfield (K := K) w') = w' :=
  localSeminorm_ext (mapToExtensionField_comapBase hb.2 w'.R) (funext fun y => by rw [liftLocalSeminorm_apply, restrictToSubfield_apply, algebraMap_invAlgebraMap])

end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer
