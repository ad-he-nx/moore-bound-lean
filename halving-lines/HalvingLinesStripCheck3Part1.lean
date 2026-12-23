module

public import HalvingLinesStripData3

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate3_chunk8 : stripCertificateChunkCheck30 3 stripCertificate3 2048 = true := by
  decide +kernel

theorem stripCertificate3_chunk9 : stripCertificateChunkCheck30 3 stripCertificate3 2304 = true := by
  decide +kernel

theorem stripCertificate3_chunk10 : stripCertificateChunkCheck30 3 stripCertificate3 2560 = true := by
  decide +kernel

theorem stripCertificate3_chunk11 : stripCertificateChunkCheck30 3 stripCertificate3 2816 = true := by
  decide +kernel

theorem stripCertificate3_chunk12 : stripCertificateChunkCheck30 3 stripCertificate3 3072 = true := by
  decide +kernel

theorem stripCertificate3_chunk13 : stripCertificateChunkCheck30 3 stripCertificate3 3328 = true := by
  decide +kernel

theorem stripCertificate3_chunk14 : stripCertificateChunkCheck30 3 stripCertificate3 3584 = true := by
  decide +kernel

theorem stripCertificate3_chunk15 : stripCertificateChunkCheck30 3 stripCertificate3 3840 = true := by
  decide +kernel

end HalvingLines
