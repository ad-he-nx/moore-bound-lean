module

public import HalvingLinesStripData2

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate2_chunk8 : stripCertificateChunkCheck30 2 stripCertificate2 2048 = true := by
  decide +kernel

theorem stripCertificate2_chunk9 : stripCertificateChunkCheck30 2 stripCertificate2 2304 = true := by
  decide +kernel

theorem stripCertificate2_chunk10 : stripCertificateChunkCheck30 2 stripCertificate2 2560 = true := by
  decide +kernel

theorem stripCertificate2_chunk11 : stripCertificateChunkCheck30 2 stripCertificate2 2816 = true := by
  decide +kernel

theorem stripCertificate2_chunk12 : stripCertificateChunkCheck30 2 stripCertificate2 3072 = true := by
  decide +kernel

theorem stripCertificate2_chunk13 : stripCertificateChunkCheck30 2 stripCertificate2 3328 = true := by
  decide +kernel

theorem stripCertificate2_chunk14 : stripCertificateChunkCheck30 2 stripCertificate2 3584 = true := by
  decide +kernel

theorem stripCertificate2_chunk15 : stripCertificateChunkCheck30 2 stripCertificate2 3840 = true := by
  decide +kernel

end HalvingLines
