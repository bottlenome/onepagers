from pathlib import Path

import bpy

for v in "ABC":
    bpy.ops.wm.read_factory_settings(use_empty=True)
    path = (
        Path(__file__).resolve().parents[2]
        / "docs/chara/hero-m/3d"
        / ("Hero-" + v + ".glb")
    )
    assert "FINISHED" in bpy.ops.import_scene.gltf(filepath=str(path))
    objects = bpy.context.scene.objects
    blocks = objects["Expression"].data.shape_keys.key_blocks
    assert list(blocks.keys())[1:] == ["Smile", "Anger", "Surprise", "Pain"]
    print(
        v, list(blocks.keys()), len(objects), sum(len(q.data.polygons) for q in objects)
    )
    assert all(len(q.data.color_attributes) for q in objects)
