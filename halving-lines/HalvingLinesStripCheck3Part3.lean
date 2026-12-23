module

public import HalvingLinesStripData3

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate3_chunk24 : stripCertificateChunkCheck30 3 stripCertificate3 6144 = true := by
  decide +kernel

theorem stripCertificate3_chunk25 : stripCertificateChunkCheck30 3 stripCertificate3 6400 = true := by
  decide +kernel

theorem stripCertificate3_chunk26 : stripCertificateChunkCheck30 3 stripCertificate3 6656 = true := by
  decide +kernel

theorem stripCertificate3_chunk27 : stripCertificateChunkCheck30 3 stripCertificate3 6912 = true := by
  decide +kernel

theorem stripCertificate3_chunk28 : stripCertificateChunkCheck30 3 stripCertificate3 7168 = true := by
  decide +kernel

theorem stripCertificate3_chunk29 : stripCertificateChunkCheck30 3 stripCertificate3 7424 = true := by
  decide +kernel

theorem stripCertificate3_chunk30 : stripCertificateChunkCheck30 3 stripCertificate3 7680 = true := by
  decide +kernel

theorem stripCertificate3_chunk31 : stripCertificateChunkCheck30 3 stripCertificate3 7936 = true := by
  decide +kernel

end HalvingLines
